import Submission.Proof.CoreAsymptotic

/-! Retained fresh roots, original allowed physical cells, and fixed-M fund
inheritance. These do not re-complete a terminal channel. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace SquareCore
open Finset SimpleGraph Balance713
open scoped Classical
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

namespace CompleteProduct
variable {G B : SimpleGraph V} {w : SquareWeight G} {t : Sym2 V → ℝ} {b : ℝ}
    (P : CompleteProduct G B b t w)
include P

theorem partnerWeight_le_card (v : SquareWeight G) (p : Sym2 V) (u : V) :
    partnerWeight t v p u ≤ (retainedPartners v p u).card := by
  calc
    _ ≤ ∑ _z ∈ retainedPartners v p u, (1:ℝ) := sum_le_sum (fun z _ => P.atom_le_one p z)
    _ = _ := by simp
end CompleteProduct

/-- Two positive triples with B-independent roots give an original allowed
physical cell. Its current weight is deliberately NOT asserted positive. -/
theorem original_cell_of_current_triples {G B : SimpleGraph V} {w : SquareWeight G}
    {t : Sym2 V → ℝ} {b R H : ℝ} (P : CompleteProduct G B b t w)
    {A : Finset (SquareKey V)} (hA : A ⊆ midMask G B t R H)
    {p : Sym2 V} {u z : V} (hu : 0 < (w.restrict A).q p u)
    (hz : 0 < (w.restrict A).q p z) (huz : u ≠ z) (hB : ¬B.Adj u z) :
    s(p,s(u,z)) ∈ squares G ∧ Allowed B s(p,s(u,z)) ∧ 0 < w.weight s(p,s(u,z)) := by
  have hsq := (pair_actual_iff G p u z).mpr
    ⟨Actual.positive_q_actual _ hu,Actual.positive_q_actual _ hz,huz⟩
  have hmid := positive_q_mid w t R H hA hu
  have hallow : Allowed B s(p,s(u,z)) := by
    intro d hd
    rcases Sym2.mem_iff.mp hd with rfl | rfl
    · exact hmid.2.1
    · simpa using hB
  refine ⟨hsq,hallow,?_⟩
  rw [P.product _ hsq,if_pos hallow]
  exact mul_pos P.b_pos (prod_pos (fun e _ => P.factor_pos e))

/-- Two fresh ORIGINAL roots forming an ACTUALLY RETAINED square, in either
diagonal role. The proof uses two different weighted reservoirs. -/
theorem fresh_retained_square {G B : SimpleGraph V} {w : SquareWeight G} {t : Sym2 V → ℝ}
    {D k σ θ d R H : ℝ} {a0 : Sym2 V → ℝ} {A : Finset (SquareKey V)}
    (I : Input G B w t D k σ θ d a0) (hR : 320 ≤ R)
    (hA : A ⊆ midMask G B t R H) (term : NumericalTerminal w alpha A)
    (hlarge : (128:ℝ)*(forbiddenBudget+30) ≤ R)
    {p : Sym2 V} (hp : 0 < (w.restrict A).demand p)
    (U : Finset V) (hU : U.card ≤ forbiddenBudget+30) :
    ∃ u z, u ∉ U ∧ z ∉ U ∧ u ≠ z ∧ 0 < (w.restrict A).matrix p s(u,z) := by
  have hm := positive_demand_mid w t R H hA hp
  have hw := term.current_width_floor I hR hA hp
  have hUc : (U.card : ℝ) ≤ forbiddenBudget+30 := by exact_mod_cast hU
  have hcard : U.card < (currentRoots (w.restrict A) p).card := by
    have hh : (U.card:ℝ) < (currentRoots (w.restrict A) p).card := by
      norm_num only [forbiddenBudget] at hlarge hUc
      linarith [hm.2.2.1,hw.2.1,hw.2.2]
    exact_mod_cast hh
  obtain ⟨u,hu,huU⟩ := exists_mem_notMem_of_card_lt_card hcard
  have hq : 0 < (w.restrict A).q p u := (mem_filter.mp hu).2
  have hpart := term.retained_partner_floor I hR hA hq
  have hpartcard := I.product.partnerWeight_le_card (w.restrict A) p u
  have hpc : U.card < (retainedPartners (w.restrict A) p u).card := by
    have hh : (U.card:ℝ) < (retainedPartners (w.restrict A) p u).card := by
      norm_num only [forbiddenBudget] at hlarge hUc
      linarith [hm.2.2.1,hpart,hpartcard]
    exact_mod_cast hh
  obtain ⟨z,hz,hzU⟩ := exists_mem_notMem_of_card_lt_card hpc
  have hmat : 0 < (w.restrict A).matrix p s(u,z) := (mem_filter.mp hz).2
  have hsq := (mask_matrix_pos w A hmat).2.1
  exact ⟨u,z,huU,hzU,(pair_actual_iff G p u z |>.mp hsq).2.2,hmat⟩

theorem masked_fixedM_funds {G : SimpleGraph V} (w : SquareWeight G)
    (A : Finset (SquareKey V)) (M : ℝ)
    (hcap : ∀ r ∈ wedges G, w.balanced r ≤ 1/M) :
    ∀ r ∈ wedges G, (w.restrict A).balanced r ≤ 1/M := by
  intro r hr
  exact (div_le_div_of_nonneg_right (w.q_mono (w.restrict_le A) _ _) (by norm_num)).trans (hcap r hr)

theorem unchanged_funds_pay {G : SimpleGraph V} (w : SquareWeight G)
    (A : Finset (SquareKey V)) (a0 : Sym2 V → ℝ)
    (hact : ∀ e, 2*w.edgeLoad e ≤ a0 e) :
    ∀ e, activity (w.restrict A) w.balanced e ≤ a0 e := by
  intro e
  rw [activity,w.balanced_load]
  have h := w.edgeLoad_mono (w.restrict_le A) e
  linarith [hact e]

end
end SquareCore
