import Submission.TestJoin5
import Submission.WorldGraph7
import Submission.WorldDiag4
import Submission.WorldTiny21
import Submission.RollFarIndex18
import Submission.RollAsymp20

/-! # Simultaneous satisfaction of the final world conditions

An enforceable conclusion is obtained on the *same* rolling model as the other
conclusions by taking the conjunction of their finite schedule controls. In
particular the rare and the ordinary mean controls below are not applied to
independently chosen worlds.
-/
namespace Erdos66.Roll
open Filter Finset AdditiveCombinatorics
open scoped Topology
open Budget7

private theorem slices5 {C : ℕ} {pmin : ℕ → ℕ} (w : World9 C pmin)
    (hnear : Near12.Stage w.M w.G.width precision)
    (hdiag : ∀ᶠ v in atTop, ∀ n r s : ℕ, r ≤ v →
      ((w.M.pairs n r s (w.M.diag r s)).card : ℝ) ≤ precision (w.G.width v)*Real.log (w.M.N v)) :
    ∀ᶠ v in atTop, ∀ n ∈ Ico (w.M.N v) (w.M.N (v+1)),
      Test16.SliceData w.M w.M.rate v n 0 (precision (w.G.width v)) := by
  have he : ∀ᶠ v in atTop, 0 < precision (w.G.width v) :=
    w.G.tendsto_width.eventually ((eventually_gt_atTop (0:ℕ)).mono fun _ hd => precision_pos hd)
  filter_upwards [hnear,hdiag,he,eventually_ge_atTop 1] with v hm hd he hv n hn
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  have S := hm n hl hu
  have hL : precision (w.G.width v)*Real.log (w.M.N v) ≤ precision (w.G.width v)*Real.log n :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast w.M.N_pos v) (by exact_mod_cast hl)) he.le
  have ha (z : Bool) : adj (v-1) z ∈ Icc (v-1) v := by cases z <;> simp [adj,mem_Icc] <;> omega
  constructor
  · intro uv; simpa only [zero_mul,zero_add] using (S.raw uv).trans hL
  · intro uv; exact (S.bad _ (ha uv.1) _ (ha uv.2)).trans hL
  · intro uv; exact (hd _ _ _ (mem_Icc.mp (ha uv.1)).2).trans hL

/-- The remaining hypotheses of this conjunction are precisely the unconditional
conclusions of the four independently checked world branches: signature entropy,
packet geometry, weighted mean interpolation, and sparse remote means. -/
theorem exists_limit_of_joint5 (h : hueSupply9 4)
    (hent : Enforceable World9.sat (fun w : World9 4 (fun _ ↦ 0) =>
      ∀ᶠ v in atTop, w.M.Entropy5 v (Real.exp (16*Real.log (w.M.L v)))))
    (hgeom : Enforceable World9.sat (fun w : World9 4 (fun _ ↦ 0) =>
      ∀ᶠ v in atTop, w.M.geomStage24 v (w.G.width v)))
    (hmeans : ∀ y : ℕ → ℝ, (∀ᶠ d in atTop, 0 < y d) → Enforceable World9.sat
       (fun w : World9 4 (fun _ ↦ 0) => Near12.Stage w.M w.G.width y))
    (hmid : Enforceable World9.sat (fun w : World9 4 (fun _ ↦ 0) => Stage7.MidLaw w.M w.G.width)) :
    ∃ A : Set ℕ, Tendsto (fun n ↦ (sumRep A n : ℝ)/Real.log n) atTop (𝓝 1) := by
  let pmin : ℕ → ℕ := fun _ ↦ 0
  have hneed : ∀ᶠ d in atTop, 0 < Stage7.need d :=
    (eventually_gt_atTop (0:ℕ)).mono fun _ hd => Stage7.need_pos hd
  have heps : ∀ᶠ d in atTop, 0 < precision d :=
    (eventually_gt_atTop (0:ℕ)).mono fun _ hd => precision_pos hd
  have hout := Stage7.enforceable_graph7 hgeom (hmeans Stage7.need hneed) hmid
  let mono := fun (w : World9 4 pmin) (P Q : Test) => @World9.sat_mono 4 pmin w P Q
  have joint := Enforceable.and mono hent (Enforceable.and mono hout
    (Enforceable.and mono (World9.enforceable_tiny21 (C:=4) (pmin:=pmin)) (Enforceable.and mono
      (hmeans precision heps) (World9.enforce_diagonal4 (C:=4) (pmin:=pmin) precision heps))))
  obtain ⟨w,e,g,t,a,d⟩ := Enforceable.realize (exists_schedule9 4 pmin h) joint
  obtain ⟨on,hon⟩ := w.M.stageSolveOfEpsSliceData5 w.rates.mono w.G.width precision Stage7.countCap
    (by intro d; dsimp [Stage7.countCap]; linarith [Nat.cast_nonneg (α:=ℝ) d])
    (Model.midLocal_of_gridWidth w.rates w.layout.eq_width)
    ((w.G.tendsto_width.eventually heps).mono fun _ h => h.le)
    (tendsto_precision.comp w.G.tendsto_width) (Schedule20.prevRatio_zero w.rates)
    (slices5 w a d) 16 e g.1 t g.2
  exact ⟨w.M.selected on, hon⟩

end Erdos66.Roll
