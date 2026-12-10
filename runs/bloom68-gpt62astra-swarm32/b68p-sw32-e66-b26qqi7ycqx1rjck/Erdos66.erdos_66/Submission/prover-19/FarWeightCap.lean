import Submission.FarKeyGraph
import Submission.HeavyKeys

/-! # Weight of a fixed pair of far-endpoint keys

Every representation with a fixed pair of keys has multiplicity at most two per
shared active digit, and at most one per other digit. The estimate at the
right-hand endpoint therefore needs just the widths of the two most recent
stages; neither a uniform cap over all historical stages nor monotonicity of the
window widths is required. -/

namespace Erdos66.Roll.FarWeightCap

open FarKeyGraph ChartRows Finset

variable {c : Chart} {raw : ℕ → ℕ → ℕ} {n k d : ℕ} {S : Finset ℕ}

/-- Exact dictionary from the graph's ordinary-index fiber to the physical row. -/
theorem weight_eq_edge (h : Supported c.key n S) (e : h.Left × h.Right) :
    h.graph.w e = Mask.edge c.key (S.image fun a => (a, n-a)) e.1.val e.2.val := by
  have hI : Function.Injective (fun a : ℕ => (a,n-a)) := fun _ _ he => congrArg Prod.fst he
  simp only [h.weight_eq, Mask.edge, filter_image, card_image_of_injective _ hI]

/-- A fixed physical-key pair, without any distributional assumptions. -/
theorem le_common (hc : HeavyKeys.LocalCaps c raw) (h : Supported c.key n S)
    (hle : ∀ a ∈ S, a ≤ n) (e : h.Left × h.Right) :
    h.graph.w e ≤ 2 ^ (c.active e.1.val.i ∩ c.active e.2.val.i).card := by
  have hD : (S.image fun a => (a,n-a)) ⊆ antidiagonal n := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    exact mem_antidiagonal.mpr (Nat.add_sub_of_le (hle a ha))
  exact (weight_eq_edge h e).trans_le (HeavyKeys.edge_le_two_pow_common hc _ hD _ _)

/-- In the small-first row, the right endpoint is in one of the two recent stages. -/
theorem right_stage (hk : 1 ≤ k) (hₗ : c.place k ≤ n) (hᵤ : n < c.place (k+1))
    {a : ℕ} (ha : a < c.place (k-1)) :
    c.stage (n-a) = k-1 ∨ c.stage (n-a) = k := by
  have hk' : (k-1)+1 = k := by omega
  have hdouble : 2*c.place (k-1) ≤ c.place k := by
    calc 2*c.place (k-1) ≤ (c.slot (k-1)).r * c.place (k-1) :=
           Nat.mul_le_mul_right _ (c.slot (k-1)).hr
         _ = c.place ((k-1)+1) := by rw [c.place_succ, Nat.mul_comm]
         _ = _ := congrArg c.place hk'
  have hmin : c.place (k-1) ≤ n-a := by omega
  have hpos := (c.place_pos _).trans_le hmin
  by_cases hnear : c.place k ≤ n-a
  · exact Or.inr ((c.stage_eq_iff hpos).mpr ⟨hnear, (Nat.sub_le ..).trans_lt hᵤ⟩)
  · exact Or.inl ((c.stage_eq_iff hpos).mpr ⟨hmin, by rw [hk']; omega⟩)

/-- Uniform cap on the supported small-first graph, in the exact real form used
by the far probability estimate. No bound on the number of edge candidates is needed. -/
theorem far_cap (hc : HeavyKeys.LocalCaps c raw) (h : Supported c.key n S)
    (hk : 1 ≤ k) (hₗ : c.place k ≤ n) (hᵤ : n < c.place (k+1))
    (hS : ∀ a ∈ S, a < c.place (k-1))
    (hprev : (c.active (k-1)).card ≤ d) (hcur : (c.active k).card ≤ d)
    (e : h.Left × h.Right) : (h.graph.w e : ℝ) ≤ (2 : ℝ)^d := by
  have hle : ∀ a ∈ S, a ≤ n := fun a ha =>
    ((hS a ha).le.trans (c.strictMono_place.monotone (Nat.sub_le k 1))).trans hₗ
  have hC := le_common hc h hle e
  obtain ⟨a,ha,hr⟩ := (h.mem_right_keys (v:=e.2.val)).mp e.2.property
  have hidx := (c.stage_of_mem_fiber hr).symm
  have hsize : (c.active e.2.val.i).card ≤ d := by
    rw [hidx]; rcases right_stage hk hₗ hᵤ (hS a ha) with hp | hp
    · rwa [hp]
    · rwa [hp]
  exact_mod_cast hC.trans (Nat.pow_le_pow_right (by decide) ((card_le_card inter_subset_right).trans hsize))

/-- The exact finite vertex types used by `FringeChart` at `smallSites`. -/
theorem eligible_cap (hc : HeavyKeys.LocalCaps c raw)
    (hk : 1 ≤ k) (hₗ : c.place k ≤ n) (hᵤ : n < c.place (k+1))
    (hprev : (c.active (k-1)).card ≤ d) (hcur : (c.active k).card ≤ d) :
    let h := eligible_supported c.key n (range (c.place (k-1)))
    ∀ e ∈ h.graph.E, (h.graph.w e : ℝ) ≤ (2 : ℝ)^d := by
  intro h e _he
  exact far_cap hc h hk hₗ hᵤ (fun _ ha => mem_range.mp (mem_eligible.mp ha).1) hprev hcur e

end Erdos66.Roll.FarWeightCap
