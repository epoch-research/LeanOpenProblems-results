import Submission.E101.Weld.TileBudget
import Mathlib.MeasureTheory.Covering.Vitali

/-! # A finite halo bill trims all centered radii at once

A pathwise weak (1,1) estimate: no stationarity, distributional assumption,
logarithmic loss in the number of dyadic scales, or second moment. Only the
bill in the explicitly enlarged crop is read. -/
namespace E101.Weld
open Finset
open scoped Classical
noncomputable section

def seeds (Y : Tile → ℝ) (o : Tile) (R K : ℕ) (η : ℝ) :=
  (square o R).filter fun z => BudgetSeed Y z K η

private theorem nested_square {o z u : Tile} {R k K : ℕ} (hz : z ∈ square o R)
    (hu : u ∈ square z k) (hk : k ≤ K) : u ∈ square o (R+K) := by
  rw [mem_square] at *; push_cast; omega

/-- The total halo weight, not just its number of bad tiles, pays for every
center failing at *some* radius ≤ K. The constant 9 is independent of K. -/
theorem maximal_bill (Y : Tile → ℝ) (o : Tile) (R K : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (hn : ∀ u ∈ square o (R+K), 0 ≤ Y u) :
    η * ((square o R).card - ((seeds Y o R K η).card : ℝ)) ≤ 9 * ∑ u ∈ square o (R+K), Y u := by
  let F := (square o R).filter fun z => ¬ BudgetSeed Y z K η
  have witness (z) (hz : z ∈ F) : ∃ n ≤ K, η*(square z n).card ≤ ∑ u ∈ square z n, Y u := by
    have h := (mem_filter.mp hz).2
    simp only [BudgetSeed,not_forall,not_le] at h
    obtain ⟨k,hk,h⟩ := h
    exact ⟨k,hk,((lt_div_iff₀ (Nat.cast_pos.mpr (card_square_pos z k))).mp h).le⟩
  let r z := if h : z ∈ F then (witness z h).choose else 0
  have hr {z} (hz : z ∈ F) : r z ≤ K ∧ η*(square z (r z)).card ≤ ∑ u ∈ square z (r z), Y u := by
    simpa only [r,dif_pos hz] using (witness z hz).choose_spec
  obtain ⟨U,hU,dis,cover⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun z => (square z (r z) : Set Tile)) (F : Set Tile) (fun z => (r z : ℝ)) 2 (by norm_num)
    (fun _ _ => Nat.cast_nonneg _) K (fun _ hz => Nat.cast_le.mpr (hr hz).1)
    (fun z _ => ⟨z,mem_square.mpr (by omega)⟩)
  let H := (F.finite_toSet.subset hU).toFinset
  have memH {z} : z ∈ H ↔ z ∈ U := Set.Finite.mem_toFinset _
  have ha : F ⊆ H.biUnion (fun z => square z (3*r z)) := by
    intro z hz
    obtain ⟨v,hv,⟨w,hw,hv'⟩,hle⟩ := cover z hz
    have hle' : r z ≤ 2*r v := by exact_mod_cast hle
    refine mem_biUnion.mpr ⟨v,memH.mpr hv,?_⟩
    have ha := mem_square.mp hw; have hb := mem_square.mp hv'; rw [mem_square]; push_cast; omega
  have hd : (H : Set Tile).PairwiseDisjoint fun v => square v (r v) := by
    intro i hi j hj ne
    exact disjoint_coe.mp (dis (memH.mp hi) (memH.mp hj) ne)
  have hb : H.biUnion (fun v => square v (r v)) ⊆ square o (R+K) := by
    intro u hu; obtain ⟨v,hv,he⟩ := mem_biUnion.mp hu
    have hv' := hU (memH.mp hv)
    exact nested_square (mem_filter.mp hv').1 he (hr hv').1
  have count' : F.card ≤ 9 * ∑ v ∈ H, (square v (r v)).card := calc
    _ ≤ _ := (card_le_card ha).trans card_biUnion_le
    _ ≤ ∑ v ∈ H, 9 * (square v (r v)).card := sum_le_sum fun v _ => by simp only [card_square]; ring_nf; omega
    _ = _ := (mul_sum ..).symm
  have bill : ∑ v ∈ H, η*(square v (r v)).card ≤ ∑ u ∈ square o (R+K), Y u := calc
    _ ≤ ∑ v ∈ H, ∑ u ∈ square v (r v), Y u := sum_le_sum fun v hv => (hr (hU (memH.mp hv))).2
    _ = _ := (sum_biUnion hd).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hb fun u hu _ => hn u hu
  have part : (seeds Y o R K η).card + F.card = (square o R).card := card_filter_add_card_filter_not ..
  have part' : ((square o R).card : ℝ) - (seeds Y o R K η).card = F.card := by exact_mod_cast
    (show ((square o R).card : ℤ) - (seeds Y o R K η).card = F.card by omega)
  have cr : (F.card:ℝ) ≤ 9 * ∑ v ∈ H, ((square v (r v)).card:ℝ) := by exact_mod_cast count'
  rw [part',← mul_sum] at *
  nlinarith only [mul_le_mul_of_nonneg_left cr hη,bill]

/-- Producer interface: a single small uncolored bill, normalized by the
*central* population. In particular it works with a Markov estimate on the
halo sum; there is no probabilistic choice per prime or per radius. -/
theorem many_seeds (Y : Tile → ℝ) (o : Tile) (R K : ℕ) {η τ : ℝ} (hη : 0 < η)
    (hn : ∀ u ∈ square o (R+K), 0 ≤ Y u)
    (small : 9 * ∑ u ∈ square o (R+K), Y u ≤ η * (τ * (square o R).card)) :
    (1-τ)*(square o R).card ≤ (seeds Y o R K η).card := by
  have h := le_of_mul_le_mul_left ((maximal_bill Y o R K hη.le hn).trans small) hη
  linarith

end
end E101.Weld
