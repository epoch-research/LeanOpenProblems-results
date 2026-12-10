import Submission.CoreColor
import Submission.PoolConstruct
import Submission.PoolBridge
import Submission.ElimScope

/-!
# Preparing a graph for local elimination

Trim the cross-edge pools *before* sampling, then keep a single sample for all
phases. The threshold applies to the order of the graph, not to a particular
graph, partition, or family of pools.
-/

namespace EG

open Erdos184.Core Finset Filter Elim

universe u v

/-- A setup, its trimmed cross-edge pools, and the simultaneous three-reservoir
sample of those very pools. `Z` is the low-phase reservoir. -/
structure Prepared {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (F : Finset V) (r : ℕ) where
  setup : Setup G F r
  d : Pools.Data G setup.label setup.parts (r ^ 400) (r ^ 416)
  S : Finset V
  Z : Finset V
  R : Bool → Finset V
  cert : setup.SampledCores (fun i : ↥(Pools.pairTypes setup.parts) ↦ d.ord i.val) S Z R
  hr : 64 ≤ r
  hmin : r ^ 1000 ≤ Fintype.card V
  hmax : Fintype.card V ≤ r ^ 1001

/-- The two coordinate balance estimates are the sampler's single tagged estimate. -/
theorem Pools.Data.ord_starBalanced {V : Type u} {K : Type v} {G : SimpleGraph V}
    {lab : V → K} {L : Finset K} {k z : ℕ} (d : Pools.Data G lab L k z) (t : Sym2 K) :
    StarBalanced (d.ord t) k := by
  classical
  rintro (x | x)
  · rw [starDegree_inl]; exact d.bal_fst_filter t x
  · rw [starDegree_inr]; exact d.bal_snd_filter t x

/-- Count only pairs of active parts, not all possible labels. -/
theorem Pools.card_pairTypes_le_scale {K : Type v} {L : Finset K} {r : ℕ}
    (hL : L.card ≤ r ^ 7) : (Pools.pairTypes L).card ≤ r ^ 14 := calc
  _ ≤ (r ^ 7) ^ 2 := (Pools.card_pairTypes_le L).trans (Nat.pow_le_pow_left hL 2)
  _ = _ := (pow_mul r 7 2).symm

namespace Prepared

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {F : Finset V} {r : ℕ}
    (p : Prepared G F r)

theorem selected_subset : p.S ⊆ F := p.cert.selected_subset.trans p.setup.eligible_subset

theorem selected_mass : Fintype.card V ≤ 262144 * p.S.card := p.cert.selected_mass

theorem selected_core {x : V} (hx : x ∈ p.S) :
    x ∈ p.setup.label x ∧ p.setup.label x ∈ p.setup.parts :=
  p.setup.eligible_core (p.cert.selected_subset hx)

theorem label_mem_selected (x : V) (hx : x ∈ p.S) : p.setup.label x ∈ p.setup.parts :=
  (p.selected_core hx).2

theorem selected_disjoint_low : Disjoint p.S p.setup.low :=
  p.setup.eligible_disjoint_low.mono_left p.cert.selected_subset

theorem selected_labels_card : (p.S.image p.setup.label).card ≤ r ^ 7 :=
  (card_le_card (image_subset_iff.mpr p.label_mem_selected)).trans p.setup.parts_card

theorem label_mem_star {x : V} (hx : x ∈ p.Z) : p.setup.label x ∈ p.setup.parts :=
  p.setup.label_mem_iff.mpr (disjoint_left.mp p.cert.star.disjoint_low hx)

theorem label_mem_high (j : Bool) {x : V} (hx : x ∈ p.R j) : p.setup.label x ∈ p.setup.parts :=
  p.setup.label_mem_iff.mpr (disjoint_left.mp (p.cert.high j).disjoint_low hx)

/-- Split the nonlow vertices into the two target sets for the main phases. -/
theorem colors : ∀ y, p.setup.label y ∈ p.setup.parts →
    y ∈ p.S ∪ p.Z ∪ p.R false ∨ y ∈ p.R true :=
  colors_of_compl_low p.setup.mem_low_iff p.cert.cover

theorem pairTypes_card : (Pools.pairTypes p.setup.parts).card ≤ r ^ 14 :=
  Pools.card_pairTypes_le_scale p.setup.parts_card

/-- Forgetting the canonical orientation preserves the selected-edge mass. -/
theorem primary_mass (t : Sym2 (Finset V)) (ht : t ∈ Pools.pairTypes p.setup.parts) :
    20 * (Pools.touch p.S (Pools.undir (p.d.ord t))).card ≤ (Pools.undir (p.d.ord t)).card := by
  rw [p.d.card_touch_undir_ord, p.d.card_undir_ord]
  exact p.cert.primary ⟨t, ht⟩

/-- The corresponding reservoir estimate, also on *unordered* edges. -/
theorem reserve_mass (t : Sym2 (Finset V)) (ht : t ∈ Pools.pairTypes p.setup.parts) (j : Bool) :
    (Pools.undir (p.d.ord t)).card ≤ 10 * (Pools.both (p.R j) (Pools.undir (p.d.ord t))).card := by
  rw [p.d.card_both_undir_ord, p.d.card_undir_ord]
  exact p.cert.reserve ⟨t, ht⟩ j

theorem twice_primary_le_reserve (t : Sym2 (Finset V)) (ht : t ∈ Pools.pairTypes p.setup.parts)
    (j : Bool) : 2 * (Pools.touch p.S (Pools.undir (p.d.ord t))).card ≤
      (Pools.both (p.R j) (Pools.undir (p.d.ord t))).card := by
  have h := (p.primary_mass t ht).trans (p.reserve_mass t ht j)
  omega

end Prepared

open scoped Classical in
/-- One threshold, uniform in the graph and in all preprocessing choices. The
rounded-down thousandth root transfers the real degree cutoff without loss. -/
theorem exists_prepared_threshold : ∃ N : ℕ,
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (F : Finset V),
      N ≤ Fintype.card V → Fintype.card V ≤ 4 * F.card →
      (∀ x ∈ F, (Fintype.card V : ℝ) ^ (995 / 1000 : ℝ) ≤ G.degree x) →
      Nonempty (Prepared G F (scale (Fintype.card V))) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_scale_bounds 64).and
    (tendsto_scale.eventually (Setup.eventually_exists_sampledCores.{u,u} 14)))
  refine ⟨N, ?_⟩
  intro V _ _ G F hn hsize hdeg
  obtain ⟨⟨hr, hmin, hmax, hlog⟩, sample⟩ := hN (Fintype.card V) hn
  obtain ⟨s⟩ := exists_setup_of_degree G F hr hmin hmax hlog hsize
    (fun x hx ↦ scale_pow_le_degree (hdeg x hx))
  obtain ⟨d⟩ := Pools.exists_data_of_scale G s.label s.parts hr s.parts_card hlog
  let E := fun i : ↥(Pools.pairTypes s.parts) ↦ d.ord i.val
  have hI : Fintype.card ↥(Pools.pairTypes s.parts) ≤ (scale (Fintype.card V)) ^ 14 := by
    rw [Fintype.card_coe]
    exact Pools.card_pairTypes_le_scale s.parts_card
  obtain ⟨S, Z, R, cert⟩ := sample s E hmin hmax hI (fun i ↦ d.ord_starBalanced i.val)
    (fun i ↦ d.ord_apart i.val) (fun i ↦ d.ord_not_low s.mem_low_iff i.val)
  exact ⟨⟨s, d, S, Z, R, cert, hr, hmin, hmax⟩⟩

open scoped Classical in
/-- To prove local elimination it suffices to finish every prepared instance
with a uniform natural packet budget `D` (which need not be positive). -/
theorem localElim_of_prepared {D : ℕ}
    (hFinish : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (F : Finset V) (r : ℕ) (p : Prepared G F r),
      ∃ P, IsPacking G P ∧ incEdges G p.S ⊆ packed P ∧ P.card ≤ D * Fintype.card V) :
    ∃ C N : ℕ, LocalElim.{u} C N := by
  obtain ⟨N, hN⟩ := exists_prepared_threshold.{u}
  refine ⟨max D 262144, N, ?_⟩
  intro V _ _ G F hn hsize hdeg
  obtain ⟨p⟩ := hN G F hn hsize hdeg
  obtain ⟨P, hP, hcover, hcount⟩ := hFinish G F _ p
  exact ⟨p.S, P, p.selected_subset,
    p.selected_mass.trans (Nat.mul_le_mul_right _ (le_max_right D 262144)),
    hcount.trans (Nat.mul_le_mul_right _ (le_max_left D 262144)), hP, incEdges_subset_iff.mp hcover⟩

end EG
