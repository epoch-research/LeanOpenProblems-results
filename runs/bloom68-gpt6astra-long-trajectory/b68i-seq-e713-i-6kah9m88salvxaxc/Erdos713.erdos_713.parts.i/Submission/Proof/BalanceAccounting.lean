import Submission.Proof.BalanceWedge

/-! Tighten all common-root funds, with no new reservoir. Exact physical
accounting: two diagonals, four square edges and two edges per funded wedge. -/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace Balance713
open Finset SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

namespace SquareWeight
@[ext] theorem ext {G : SimpleGraph V} {w v : SquareWeight G}
    (h : ∀ q, w.weight q = v.weight q) : w = v := by
  cases w
  cases v
  congr
  exact funext h

theorem edgeLoad_zero_off {G : SimpleGraph V} (w : SquareWeight G)
    {e : Sym2 V} (he : e ∉ G.edgeFinset) : w.edgeLoad e = 0 := by
  classical
  apply sum_eq_zero
  intro q _
  rw [if_neg (fun h => he (incident_mem_edges h))]
end SquareWeight

theorem fundLoad_zero_off {G : SimpleGraph V} (mu : WedgeKey V → ℝ)
    {e : Sym2 V} (he : e ∉ G.edgeFinset) : fundLoad G mu e = 0 := by
  classical
  apply sum_eq_zero
  intro r hr
  rw [if_neg (fun h => he (wedge_incidence_physical (mem_wedges _ _ |>.mp hr) h))]

namespace SquareWeight
variable {G : SimpleGraph V} (w : SquareWeight G)

theorem total_demand : (∑ p, w.demand p) = 2 * w.mass := by
  classical
  unfold demand
  rw [sum_comm]
  simp only [← Sym2.mem_toFinset]
  calc
    _ = ∑ q ∈ squares G, (q.toFinset.card : ℝ) * w.weight q := by
      apply sum_congr rfl
      intro q _
      rw [sum_mask_subset univ q.toFinset (subset_univ _) (fun _ => w.weight q)]
      simp only [sum_const, nsmul_eq_mul]
    _ = 2 * w.mass := by
      simp only [mass, mul_sum]
      apply sum_congr rfl
      intro q hq
      rw [diagonal_card hq]
      norm_num

theorem total_edgeLoad : (∑ e ∈ G.edgeFinset, w.edgeLoad e) = 4 * w.mass := by
  classical
  rw [sum_subset (subset_univ G.edgeFinset)
    (fun e _ he => w.edgeLoad_zero_off he)]
  unfold edgeLoad
  rw [sum_comm]
  calc
    _ = ∑ q ∈ squares G, ((squareEdges G q).card : ℝ) * w.weight q := by
      apply sum_congr rfl
      intro q _
      simp only [← mem_squareEdges]
      rw [sum_mask_subset univ (squareEdges G q) (subset_univ _) (fun _ => w.weight q)]
      simp only [sum_const, nsmul_eq_mul]
    _ = 4 * w.mass := by
      simp only [mass, mul_sum]
      apply sum_congr rfl
      intro q hq
      rw [squareEdges_card hq]
      norm_num

end SquareWeight

theorem total_funding (G : SimpleGraph V) (mu : WedgeKey V → ℝ) :
    (∑ p, funding G mu p) = ∑ r ∈ wedges G, mu r := by
  simp only [funding, roots, wedges, sum_filter, Fintype.sum_prod_type]

theorem total_fundLoad (G : SimpleGraph V) (mu : WedgeKey V → ℝ) :
    (∑ e ∈ G.edgeFinset, fundLoad G mu e) = 2 * ∑ r ∈ wedges G, mu r := by
  classical
  rw [sum_subset (subset_univ G.edgeFinset) (fun e _ he => fundLoad_zero_off mu he)]
  unfold fundLoad
  rw [sum_comm]
  calc
    _ = ∑ r ∈ wedges G, ((wedgeEdges r).card : ℝ) * mu r := by
      apply sum_congr rfl
      intro r _
      rw [sum_mask_subset univ (wedgeEdges r) (subset_univ _) (fun _ => mu r)]
      simp only [sum_const, nsmul_eq_mul]
    _ = 2 * ∑ r ∈ wedges G, mu r := by
      rw [mul_sum]
      apply sum_congr rfl
      intro r hr
      rw [wedgeEdges_card (mem_wedges _ _ |>.mp hr)]
      norm_num

theorem fundLoad_mono {G : SimpleGraph V} {mu nu : WedgeKey V → ℝ}
    (h : ∀ r, mu r ≤ nu r) (e : Sym2 V) : fundLoad G mu e ≤ fundLoad G nu e := by
  apply sum_le_sum
  intro r _
  split_ifs <;> first | exact h r | exact le_rfl

theorem funding_mono {G : SimpleGraph V} {mu nu : WedgeKey V → ℝ}
    (h : ∀ r, mu r ≤ nu r) (p : Sym2 V) : funding G mu p ≤ funding G nu p :=
  sum_le_sum (fun v _ => h (p,v))

namespace FundedPack
variable {G : SimpleGraph V} {b M : ℝ} (F : FundedPack G b M)

theorem positive_fund_actual {r : WedgeKey V} (h : 0 < F.mu r) : IsWedge G r := by
  by_contra hn
  have hz := F.wedge_off r (fun hr => hn (mem_wedges _ _ |>.mp hr))
  linarith

theorem positive_fund_incidence {r : WedgeKey V} (h : 0 < F.mu r)
    {e : Sym2 V} (he : e ∈ wedgeEdges r) : e ∈ G.edgeFinset :=
  wedge_incidence_physical (F.positive_fund_actual h) he

theorem funding_le_codegree (p : Sym2 V) : funding G F.mu p ≤ (pairCodegree G p : ℝ) / M := by
  calc
    funding G F.mu p ≤ ∑ v ∈ roots G p, (1:ℝ)/M := by
      apply sum_le_sum
      intro v hv
      exact F.wedge_cap (p,v) (mem_wedges _ _ |>.mpr (mem_roots _ _ _ |>.mp hv))
    _ = (pairCodegree G p : ℝ) / M := by simp [pairCodegree, div_eq_mul_inv]

/-- This is always the CURRENT host codegree. -/
theorem demand_le_codegree (p : Sym2 V) : F.pack.demand p ≤ (pairCodegree G p : ℝ) / M :=
  (F.funded p).trans (F.funding_le_codegree p)

def fundScale (p : Sym2 V) : ℝ := F.pack.demand p / funding G F.mu p

theorem fundScale_nonneg (p : Sym2 V) : 0 ≤ F.fundScale p :=
  div_nonneg (F.pack.demand_nonneg p) (funding_nonneg F.mu_nonneg p)

theorem fundScale_le_one (p : Sym2 V) : F.fundScale p ≤ 1 := by
  by_cases h : funding G F.mu p = 0
  · simp [fundScale,h]
  · exact (div_le_one (lt_of_le_of_ne (funding_nonneg F.mu_nonneg p) (Ne.symm h))).mpr (F.funded p)

def tightMu (r : WedgeKey V) : ℝ := F.mu r * F.fundScale r.1

theorem tightMu_nonneg (r : WedgeKey V) : 0 ≤ F.tightMu r :=
  mul_nonneg (F.mu_nonneg r) (F.fundScale_nonneg r.1)

theorem tightMu_le (r : WedgeKey V) : F.tightMu r ≤ F.mu r := by
  simpa only [tightMu, mul_one] using mul_le_mul_of_nonneg_left (F.fundScale_le_one r.1) (F.mu_nonneg r)

theorem tightMu_funding (p : Sym2 V) : funding G F.tightMu p = F.pack.demand p := by
  change (∑ v ∈ roots G p, F.mu (p,v) * F.fundScale p) = F.pack.demand p
  rw [← sum_mul]
  change funding G F.mu p * (F.pack.demand p / funding G F.mu p) = F.pack.demand p
  by_cases h : funding G F.mu p = 0
  · have hz : F.pack.demand p = 0 := le_antisymm (by simpa only [h] using F.funded p)
      (F.pack.demand_nonneg p)
    simp only [hz, zero_div, mul_zero]
  · exact mul_div_cancel₀ _ h

/-- Deterministic proportional reduction, independently at every pair.
Every returned fund is no larger than its old fund. -/
def tighten : FundedPack G b M where
  pack := F.pack
  mu := F.tightMu
  mu_nonneg := F.tightMu_nonneg
  square_off := F.square_off
  wedge_off r hr := by simp only [tightMu, F.wedge_off r hr, zero_mul]
  square_cap := F.square_cap
  wedge_cap r hr := (F.tightMu_le r).trans (F.wedge_cap r hr)
  budget e he := (add_le_add (le_refl (F.pack.edgeLoad e))
    (fundLoad_mono (G := G) F.tightMu_le e)).trans (F.budget e he)
  funded p := (F.tightMu_funding p).ge

@[simp] theorem tighten_pack : F.tighten.pack = F.pack := rfl

theorem tighten_mu_le (r : WedgeKey V) : F.tighten.mu r ≤ F.mu r := F.tightMu_le r

theorem tighten_tight : F.tighten.Tight := F.tightMu_funding

theorem tight_total_funds (h : F.Tight) : (∑ r ∈ wedges G, F.mu r) = 2 * F.pack.mass := by
  change ∀ p, funding G F.mu p = F.pack.demand p at h
  rw [← total_funding G F.mu]
  simp_rw [h]
  exact F.pack.total_demand

/-- Four square-edge uses plus four funded incidence uses per unit mass. -/
theorem tight_total_activity (h : F.Tight) :
    (∑ e ∈ G.edgeFinset, activity F.pack F.mu e) = 8 * F.pack.mass := by
  simp only [activity, sum_add_distrib, F.pack.total_edgeLoad, total_fundLoad, F.tight_total_funds h]
  ring

theorem total_activity_le_edges : (∑ e ∈ G.edgeFinset, activity F.pack F.mu e) ≤ G.edgeFinset.card := by
  calc
    _ ≤ ∑ _e ∈ G.edgeFinset, (1:ℝ) := sum_le_sum (fun e he => F.budget e he)
    _ = _ := by simp

/-- The e/8 bound holds even before surplus funds are tightened. -/
theorem mass_le_edge_eighth : F.pack.mass ≤ (G.edgeFinset.card : ℝ) / 8 := by
  have h := F.tighten.total_activity_le_edges
  rw [F.tighten.tight_total_activity F.tighten_tight, F.tighten_pack] at h
  linarith

end FundedPack
end
end Balance713
