import Submission.Proof66.Work66.CodeGlue
import Submission.Proof66.Work66.Chosen
/-! The scheduled parabolic layout satisfies the entropy, feasibility and
fixed-cell bounds for the categorical sampling law. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace E66.Master
open Filter Finset Erdos66Profile AdditiveCombinatorics
open scoped Topology
variable (m : Master)

theorem rate_conditions : m.L.RatesOK := by
  obtain ⟨hl,hk,hs,hm⟩ := m.scheduled.tail_numerics
  refine ⟨m.scheduled.card_targets,?_,hl,hk,?_,hm⟩
  · filter_upwards [m.scheduled.cellMass_feasible m.budget] with i hi h hh using (hi h hh.1).2
  · filter_upwards [hs] with j hj
    exact hj.trans (mul_le_of_le_one_left (Real.rpow_nonneg (m.L.T_nonneg j) _) (by norm_num))

theorem all_root_bounds (i j : ℕ) : Layout.Cells.upperRootBound m.L i j := by
  intro s hs u hu v hv
  exact m.root_cap (hu.trans_le (m.active_tag_le (mem_inter.mp hs).1))
    (hv.trans_le (m.active_tag_le (mem_inter.mp hs).2))

theorem cap_conditions : m.L.CapsOK :=
  m.L.capsOK_of_geometry (m.scheduled.bot_eq ▸ m.G.bottom_mono) (m.scheduled.bot_eq ▸ m.G.bot_tendsto)
    m.scheduled.tags_dvd_archive (Eventually.of_forall (fun j i _ => m.all_root_bounds i j))
    m.scheduled.branches16 m.scheduled.target_log_upper m.scheduled.farIdx_archive

theorem profile_conditions : m.L.SmallProfiles := by
  apply m.L.smallProfiles_of_geometry m.cap_conditions (m.scheduled.bot_eq ▸ m.G.bottom_mono) _
    m.scheduled.tags_dvd_archive _ (Eventually.of_forall (fun j i _ => m.all_root_bounds i j))
  · exact fun δ hδ => m.scheduled.small_codeSpace m.budget hδ
  · simpa only [m.scheduled.bot_eq,m.G.index_sub_bottom] using m.G.k_tendsto.eventually_ge_atTop 4
  · filter_upwards [m.scheduled.pair_archive_divisibility] with j hj i hi using (hj _ hi).1

/-- Once its nominal mean is calibrated, the model gives ordered representation
counts asymptotic to the natural logarithm along every natural target. -/
theorem realizes_log (hm : m.L.MeansOK) :
    ∃ A : Set ℕ, Tendsto (fun n => (sumRep A n : ℝ)/Real.log n) atTop (𝓝 1) := by
  apply m.L.exists_set_of_layout m.rate_conditions hm m.cap_conditions m.profile_conditions
  apply Layout.Cells.partition_loss m.L _ (Eventually.of_forall fun j => m.all_root_bounds j j) m.scheduled.branches16
  exact m.scheduled.tags_dvd_archive.mono (fun j h => h j (by omega))

end E66.Master
