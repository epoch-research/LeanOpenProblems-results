import Submission.Proof66.Work66.TailBudget
import Submission.Proof66.Work66.NearInputs
import Submission.Proof66.Work66.StageSmooth

/-! Numerical, algebraic and combinatorial inputs for the near-stage mean. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.Master
open Finset Filter Real
open scoped Topology
variable (m : Master)

theorem scaleControl : m.L.ScaleControl :=
  ⟨m.scheduled.scale_rise_offset 9, m.scheduled.scale_lower, m.scheduled.scale_upper⟩

theorem width_atTop : Tendsto m.L.width atTop atTop := by
  convert m.G.k_tendsto using 1
  funext j; simp [Layout.width, m.scheduled.bot_eq,m.G.index_sub_bottom]

def maxBad (j:ℕ) := (m.G.nearWindow j).sup (irregBound m.G)

theorem nearInputs : m.L.NearInputs (fun s ↦ 4*m.L.J s) (fun s ↦ (m.X s).1) m.maxBad := by
  classical
  have h := m.scheduled
  have ij {i j : ℕ} (hi : i ∈ Layout.nearIdx j) : i ≤ j ∧ j ≤ i+20 := by
    have := Finset.mem_Ico.mp hi
    omega
  constructor
  · filter_upwards [h.pair_archive_divisibility] with j hj i hi
    have hm : Monotone m.L.bot := h.bot_eq ▸ m.G.bottom_mono
    exact ⟨hm (ij hi).1, (hj i hi).1,h.pair_tag_le_twice hi,(hj i hi).2⟩
  · intro ε he
    filter_upwards [h.pairGuard_bound m.budget.tag_le_guard ε he,h.pairArchive_bound ε he] with j hg ha i hi
    exact ⟨ha i hi,hg i hi⟩
  · exact Eventually.of_forall fun j i hi s hs sx hx sy hy ↦ by
      obtain ⟨η,hη,he⟩ := m.near_root_table hi hs sx sy hx hy
      exact ⟨η,fun H _ ↦ hη H,he⟩
  · intro ε he
    obtain ⟨I,hI⟩ := eventually_atTop.mp (m.G.signError_tendsto.eventually_le_const he)
    filter_upwards [eventually_ge_atTop (I+4)] with j hj i hi n _hn
    have hne := Finset.mem_Ico.mp hi
    have hδ : m.G.signError i ≤ ε := hI i (by omega)
    refine ⟨Erdos66.curvaturePairs (m.L.J i) (m.L.J j) (n % m.L.J i), fun u v ↦ Erdos66.mem_curvaturePairs,?_⟩
    intro S hS η hη
    simp only [h.tags_eq] at hη ⊢
    have h' := Grid.Prescribes.cyclic m.G m.prescribed i j (ij hi).1 (ij hi).2 S
      (by simpa only [Layout.active,h.bot_eq] using hS) (n % m.G.tags i) (Nat.mod_lt _ (m.G.tags_pos _)) η hη
    exact h'.trans (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _))
  · exact Eventually.of_forall fun j i _ s hs ↦ by
      have hi := (Finset.mem_inter.mp hs).1
      have hj := (Finset.mem_inter.mp hs).2
      refine ⟨m.active_tag_le hj,fun u hu v hv sx _ sy _ ↦
        m.root_cap (hu.trans_le (m.active_tag_le hi)) (hv.trans_le (m.active_tag_le hj)) sx sy, ?_⟩
      intro H _ sx _ sy _
      have ht : s ∈ m.G.nearWindow j := by
        have hS := Finset.mem_Ico.mp hj
        rw [h.bot_eq] at hS
        change j - m.G.k j ≤ s ∧ s<j at hS
        apply Finset.mem_Icc.mpr; omega
      exact ((m.protected_slot s).irregular H sx sy).trans (Finset.le_sup (f:=irregBound m.G) ht)
  · filter_upwards [m.exceptional_budget (12*(10:ℝ)^7) 2 (by norm_num)] with j hj
    simpa only [Layout.width,Layout.rareRate,maxBad,Grid.ell,h.bot_eq,m.G.index_sub_bottom,mul_right_comm (12*(10:ℝ)^7*↑(m.G.k j))] using hj.2

end E66.Master
