import Submission.WallTrace
import Submission.SweepBlocks
set_option autoImplicit false
noncomputable section
namespace WallDense
open WallStrands WallCuts WallCircles WallScene WallTrace
open Erdos104.RankSweep Finset
attribute [local instance low] Classical.propDecidable
def G (D : ℕ) : ℕ := 1 + 4 * cutBound D 2 * (perSite D)^2 + 2 * perSite D
variable {c : Chart} {D : ℕ} {S : Scene c D} {μ : Type*} {A : Input S μ} (O : A.Output)
theorem budget {N : ℕ} (hR : 2 * A.V.card ≤ N) :
    N^2 + O.tr.S + N * O.tr.C ≤ G D * N^2 := by
  have hV : A.V.card ≤ N := by omega
  have h := Nat.mul_le_mul_right (perSite D) hV
  have hs := O.swaps.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))
  have hc := O.changes.trans (Nat.mul_le_mul_left 2 h)
  calc
    _ ≤ N^2 + 2 * (2 * cutBound D 2) * (N * perSite D)^2 + N * (2 * (N * perSite D)) :=
      Nat.add_le_add (Nat.add_le_add_left hs _) (Nat.mul_le_mul_left N hc)
    _ = _ := by unfold G; ring
theorem exists_dense_sweep {N K : ℕ} {δ : ℝ} (hK : 2 ≤ K) (hKN : K ≤ N)
    (hT : A.T.card ≤ N) (hR : 2 * A.V.card ≤ N) (hδ : 0 < δ)
    (hd : δ * (N : ℝ)^2 ≤ A.E.card) :
    ∃ l, O.m.DenseSweep N K l 1 (G D) δ :=
  O.m.exists_dense_sweep hK hKN hT hR hδ (by rwa [O.all_eq]) O.cap (budget O hR)
def anchors (A : Input S μ) (K w : ℕ) : Finset Pt :=
  (levelsIn A.T.card K w).image fun j => c.γ (sampleAt A.T j)
def freeSites (K l : ℕ) (block : Block) : Finset Pt :=
  (occupants O.tr.row K l A.T.card block).image ID.site
theorem owned_geometry {K l : ℕ} {block : Block} {e : μ} (he : e ∈ O.m.owned K l block) :
    e ∈ A.E ∧ c.γ (A.t e) ∈ anchors A K block.1 ∧
      A.b e ∈ freeSites O K l block ∧ A.w e ∈ freeSites O K l block := by
  have heA : e ∈ A.E := O.all_eq ▸ (O.m.mem_owned.mp he).1
  obtain ⟨ht, hr, hleft, hright⟩ := O.m.owned_local he
  have hx : sampleAt A.T (O.m.time e) = A.t e := by
    rw [O.time_eq]; exact sampleAt_level (A.at_sample e heA)
  have hr₀ := (Nat.lt_succ_self _).trans hr
  have names := O.entries e heA
  simp only [List.getElem?_eq_getElem hr₀, List.getElem?_eq_getElem hr, Option.map_some,
    Option.some.injEq] at names
  exact ⟨heA, mem_image.mpr ⟨_, ht, congrArg c.γ hx⟩,
    mem_image.mpr ⟨_, hleft, names.1⟩, mem_image.mpr ⟨_, hright, names.2⟩⟩
theorem card_anchors_le (A : Input S μ) {K : ℕ} (hK : 0 < K) (w : ℕ) :
    (anchors A K w).card ≤ K := card_image_le.trans (card_levelsIn_le hK _ _)
theorem dense_block_bounds {K l : ℕ} {δ : ℝ} {block : Block} (hK : 0 < K)
    (hb : block ∈ O.m.dense K l 1 (G D) δ) :
    (anchors A K block.1).card ≤ K ∧ (freeSites O K l block).card ≤ width 1 (G D) δ * K ∧
      δ / 48 * (K : ℝ)^2 ≤ (O.m.owned K l block).card :=
  ⟨card_anchors_le A hK _, card_image_le.trans (O.m.mem_dense.mp hb).2.1,
    (O.m.mem_dense.mp hb).2.2⟩
theorem retained_mass {N K l : ℕ} {δ : ℝ} (sweep : O.m.DenseSweep N K l 1 (G D) δ) :
    A.E.card ≤ 4 * ∑ block ∈ O.m.dense K l 1 (G D) δ, (O.m.owned K l block).card ∧
      A.E.card ≤ 4 * K^2 * (O.m.dense K l 1 (G D) δ).card := by
  exact ⟨by simpa only [O.all_eq] using sweep.quarter, by simpa only [O.all_eq, mul_one] using sweep.many⟩
end WallDense
