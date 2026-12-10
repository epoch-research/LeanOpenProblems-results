import Submission.RemoteRate6
import Submission.LocalField16

/-! # Stage-uniform expected mass for the actual rolling mask and midremote filters -/

namespace Erdos66.Roll.RemoteMass
open Filter Finset
variable (M : Model)

lemma sliceCharts_of_cap {cap : ℕ→ℕ}
    (hcap : ∀ t c, c∈M.wall t → M.k t ≤ cap c)
    (hnz : ∀ c, ∀ i<cap c, (M.slope c i : ZMod (M.p c)) ≠ 0)
    (hsum : ∀ c, ∀ i<cap c, ∀ j<cap c, (M.slope c i : ZMod (M.p c)) + M.slope c j ≠ 0)
    (r s : ℕ) : SliceCharts M r s := by
  have hu (t c) (hc:c∈M.wall t) (i) (hi:i < M.k t) := hnz c i (hi.trans_le (hcap t c hc))
  refine ⟨hu r,hu s,?_⟩
  intro c hr hs i hi j hj X _ Y _
  exact M.card_rootFinset_le_two c i j X Y (hu r c hr i hi) (hu s c hs j hj)
    (hsum c i (hi.trans_le (hcap r c hr)) j (hj.trans_le (hcap s c hs)))

lemma gap4 (d : ℕ) (l : ℝ) : 4*gap d*l = l/(512*((d:ℝ)+2)^2) := by unfold gap; field_simp; ring

/-- Uniform scalar requirements on a receiving epoch and target. `Schedule20.mid_mean_inputs`
follows from the window growth schedule and supplies exactly these four inequalities. -/
def MidInputs (D : ℕ→ℕ) : Prop := ∀ᶠ v : ℕ in atTop, ∀ s, v - 1 ≤ s → s ≤ v → ∀ n,
    M.N v ≤ n → n < M.N (v + 1) → (∀ c∈M.wall s,(M.rad c)^2  ≤  M.L s) ∧
    Real.log (M.N v)/(512*((D v:ℝ)+2)^2)  ≤  Real.log n - Real.log (M.N (v - 1)) ∧
    Real.log (M.N v)/(512*((D v:ℝ)+2)^2)  ≤  Real.log (M.L s) ∧
    Real.log n  ≤  2*Real.log (M.N v)

/-- The keep function is definitionally `M.midKeep n v s` from `RollFarFamily18`. The sum
is the product-rate center for any oriented subgraph. -/
theorem eventual_mid_keep {D J : ℕ→ℕ} (hsat : M.meets D J stageGood)
    (hcharts : ∀ r s, SliceCharts M r s) (hscale : MidInputs M D)
    (hH : ∀ᶠ v in atTop, ∀ r ≤ v, ∀ s ≤ v, overhead M r s  ≤  Hmax (D v) (J v)) :
    ∀ᶠ v in atTop, ∀ n, M.N v ≤ n → n < M.N (v + 1) → ∀ r ≤ v, ∀ s ≤ v, v - 1 ≤ s →
      ∀ E ⊆ M.pairs n r s (fun a b => a < M.N (v - 1) ∧ M.L s ≤ a ∧ n ≤ 2*b),
      (∑ e∈E, M.rate (M.key r e.1)*M.rate (M.key s e.2))  ≤  1 := by
  have hmeet := Model.meets_self hsat (fun v => Real.log (M.N v)) (Eventually.of_forall fun v =>
    Real.log_le_log (Nat.cast_pos.mpr (M.U_pos _)) (Nat.cast_le.mpr ((M.U_mono (show v-6*D v - 10  ≤  v by omega)).trans (M.U_le_N _))))
  filter_upwards [hmeet,hscale,hH] with v hgood hscale hH
  intro n hn hn' r hr s hs hs' E hE
  obtain ⟨hmesh,hgap,hLs,hnl⟩ := hscale s hs' hs n hn hn'
  refine epoch_mass_le_one M (canonical_rateBound M) (hcharts r s) hE ?_ hmesh ((M.N_pos v).trans_le hn)
    (M.N_pos (v - 1)) ((gap4 _ _).le.trans hgap) ((gap4 _ _).le.trans hLs) hnl (hH r hr s hs) hgood
  intro e he
  have h := ((mem_pairs_iff M).mp (hE he)).2.2.2.2.2.2.2
  exact ⟨h.2.1,h.1.le⟩

end Erdos66.Roll.RemoteMass
