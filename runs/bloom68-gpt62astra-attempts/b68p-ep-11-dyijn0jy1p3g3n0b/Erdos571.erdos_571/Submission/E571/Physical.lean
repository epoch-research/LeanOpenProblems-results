import Submission.E571.PhysicalRouting
import Submission.E571.Densify

/-! # Physical trees and the clean-power realization interface

A failed ordinary upper yields a `HostSeq` on which *every* root tuple
fails the `FullAmple` test at a fixed finite budget. Thus proving that such
countersequences are impossible suffices; no asymptotic counting assertion is
assumed of the kernel or of its proper patches in this file.
-/

noncomputable section
open SimpleGraph Function Filter
open scoped Classical
namespace Erdos571.Upper

/-- Package the ordinary regularized countersequence in `Model`'s format.
The degree multiplier is rounded *up*, uniformly in the sequence index. -/
theorem HostSeq.exists_free_of_not_upper {W : Type*} (T : SimpleGraph W) {β : ℝ}
    (hβ : 0 < β) (hb : β < 1) (bad : ¬ Densify.Upper T (1+β)) :
    ∃ H : HostSeq β, ∀ i, T.Free (H.G i) := by
  obtain ⟨n,d,G,spec,ng,ratio⟩ := Regular.countersequence_of_not_isBigO T hβ hb bad
  have dg : Tendsto d atTop atTop := (tendsto_natCast_atTop_iff (R := ℝ)).mp
    (tendsto_atTop_mono (fun i => div_le_self (Nat.cast_nonneg (d i))
      (Real.one_le_rpow (by exact_mod_cast (spec i).1 : 1 ≤ (n i : ℝ)) hβ.le)) ratio)
  refine ⟨⟨n,d,G,⌈Regular.regularK β⌉₊, fun i => (spec i).1, fun i => (spec i).2.1,
    fun i => (spec i).2.2.1, ?_, ?_, ng, dg, ratio⟩, fun i => (spec i).2.2.2.1⟩
  · intro i x; exact_mod_cast ((spec i).2.2.2.2 x).1
  · intro i x
    exact_mod_cast ((spec i).2.2.2.2 x).2.trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil (Regular.regularK β)) (Nat.cast_nonneg (d i)))

namespace Kernel
variable (K : Kernel) {k t N : ℕ}

/-- Failure of the upper excludes all `N`-ample tuples in all members of one
countersequence. The requested threshold may be any overestimate. -/
theorem avoiding_sequence_of_not_upper (hk : 2 ≤ k) {β : ℝ} (hβ : 0 < β) (hb : β < 1)
    (hN : K.powerBudget k t ≤ N) (bad : ¬ Densify.Upper ((K.rootedPhys hk).finPower t) (1+β)) :
    ∃ H : HostSeq β, ∀ i (v : K.A → H.V i), ¬K.FullAmple k (H.G i) N v := by
  obtain ⟨H,hfree⟩ := HostSeq.exists_free_of_not_upper _ hβ hb bad
  exact ⟨H,fun i => K.not_fullAmple_of_free hk hN (hfree i)⟩

theorem upper_of_no_avoiding_sequence (hk : 2 ≤ k) {β : ℝ} (hβ : 0 < β) (hb : β < 1)
    (hN : K.powerBudget k t ≤ N)
    (force : ∀ H : HostSeq β, (∀ i (v : K.A → H.V i), ¬ K.FullAmple k (H.G i) N v) → False) :
    Densify.Upper ((K.rootedPhys hk).finPower t) (1+β) := by
  by_contra bad
  obtain ⟨H,hh⟩ := K.avoiding_sequence_of_not_upper hk hβ hb hN bad
  exact force H hh

theorem bonds_pos : 0 < K.bonds := by
  have h := Fintype.one_lt_card_iff_nontrivial.mpr (show Nontrivial K.A from ⟨K.tip0, K.tip1, K.tips_ne⟩)
  rw [K.card_nodes] at h; omega

theorem bonds_lt_physicalEdges (hk : 2 ≤ k) : K.bonds < K.physicalEdges k := by
  have h := Nat.mul_le_mul_right K.bonds hk
  have := K.bonds_pos
  unfold physicalEdges; omega

/-- Realize the prescribed density with this very tree. `force` is precisely
the contradiction needed by an incidence proof: it may assume *every* tuple
in *every* graph of the supplied sequence fails at threshold `N`. -/
theorem realizedByCleanPowers_of_no_avoiding (hk : 2 ≤ k) {β : ℚ} (hβ : 0 < β) (hb : β < 1)
    (balance : β * K.physicalEdges k = K.bonds)
    (force : ∀ (N : ℕ) (H : HostSeq (β : ℝ)), (∀ i (v : K.A → H.V i),
      ¬ K.FullAmple k (H.G i) N v) → False) : RealizedByCleanPowers (1-β)⁻¹ := by
  have hlt := K.bonds_lt_physicalEdges hk
  have he : (0 : ℚ) < K.physicalEdges k := by exact_mod_cast (Nat.zero_le _).trans_lt hlt
  refine ⟨K.physicalEdges k - K.bonds, K.physicalEdges k, K.bonds+1, K.rootedPhys hk,
    Nat.sub_pos_of_lt hlt, Nat.sub_le .., Nat.succ_pos _, ?_, K.rootedPhys_card_edges hk,
    (K.rootedPhys_isTree hk).isBipartite, (K.rootedPhys_isTree hk).connected, ?_⟩
  · rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff he.ne', Nat.cast_sub hlt.le]; linarith
  · intro t
    have hup := K.upper_of_no_avoiding_sequence hk (by exact_mod_cast hβ : (0 : ℝ) < β)
      (by exact_mod_cast hb : (β : ℝ) < 1) (le_refl (K.powerBudget k t)) (force _)
    simpa only [Rat.cast_inv, inv_inv, Rat.cast_sub, Rat.cast_one, show 2-(1-(β:ℝ)) = 1+β by ring] using hup

/-- Positive form, for proofs that directly produce arbitrarily fresh tuples. -/
theorem realizedByCleanPowers_of_fullAmple (hk : 2 ≤ k) {β : ℚ} (hβ : 0 < β) (hb : β < 1)
    (balance : β * K.physicalEdges k = K.bonds)
    (force : ∀ (N : ℕ) (H : HostSeq (β : ℝ)), ∃ (i : ℕ) (v : K.A → H.V i), K.FullAmple k (H.G i) N v) :
    RealizedByCleanPowers (1-β)⁻¹ := by
  apply K.realizedByCleanPowers_of_no_avoiding hk hβ hb balance
  intro N H avoid; obtain ⟨i,v,hv⟩ := force N H; exact avoid i v hv

/-- The final Engel kernel already supplies the exact numerical identity. -/
theorem final_realizedByCleanPowers_of_no_avoiding (β : ℚ) (hβ : 0 < β) (hb : β ≤ 1/2)
    (force : ∀ (N : ℕ) (H : HostSeq (β : ℝ)),
      (∀ i (v : (finalKernel β hβ).A → H.V i),
        ¬ (finalKernel β hβ).FullAmple (Engel.k β) (H.G i) N v) → False) :
    RealizedByCleanPowers (1-β)⁻¹ :=
  (finalKernel β hβ).realizedByCleanPowers_of_no_avoiding (Engel.two_le_k hβ hb) hβ (by linarith)
    (final_exact β hβ) force

end Kernel
end Erdos571.Upper
