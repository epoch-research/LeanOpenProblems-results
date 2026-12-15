import Submission.Window

/-! # Infinitesimal windows for arbitrary bounded functions -/

namespace Erdos508.Average
open Filter Topology
noncomputable section

structure Lens (x : ℝ) extends Mean ℝ where
  localize : ∀ {f g : ℝ → ℝ}, f =ᶠ[𝓝 x] g → toMean f = toMean g
  eval_cont : ∀ {f : ℝ → ℝ}, ContinuousAt f x → toMean f = f x
  transfer : ∀ {f g : ℝ → ℝ}, Bnd f → Bnd g → (∀ M : Mean ℝ, Nice M → M f = M g) →
    toMean f = toMean g

theorem has_lens (x : ℝ) : Nonempty (Lens x) := by
  obtain ⟨T,hT⟩ := has_trans
  let u := Ultrafilter.of (𝓝[>] (0:ℝ))
  have le : (u : Filter ℝ) ≤ 𝓝[>] (0:ℝ) := Ultrafilter.of_le _
  let A := window T x
  have loc {p : ℝ → Prop} (hp : ∀ᶠ y in 𝓝 x, p y) :
      ∀ᶠ d in (u : Filter ℝ), ∀ t, p (x + d * Int.fract t) := by
    obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp hp
    apply le
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with d hd hd' t
    have ⟨a,b⟩ := window_mem (b := x) (show 0 < d from hd) t
    apply h
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr a)]
    exact (sub_lt_iff_lt_add'.mpr b).trans hd'
  refine ⟨Mean.limit u A,?_,?_,?_⟩
  · intro f g e
    change Filter.lim (Filter.map (fun d => A d f) (u : Filter ℝ)) = Filter.lim (Filter.map (fun d => A d g) (u : Filter ℝ))
    apply congrArg Filter.lim
    apply Filter.map_congr
    filter_upwards [loc e] with d hd
    exact T.cong hd
  · intro f h
    apply Tendsto.limUnder_eq
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have c := h.eventually (Metric.ball_mem_nhds (f x) (half_pos he))
    filter_upwards [loc c] with d hd
    let w := fun t => f (x + d * Int.fract t)
    have b (t) : |w t - f x| ≤ ε/2 := by
      rw [← Real.dist_eq]
      exact (Metric.mem_ball.mp (hd t)).le
    have bw : Bnd w := by
      have : Bnd (fun t => w t - f x) := ⟨_,b⟩
      simpa using this.add (Bnd.const (f x))
    have a := T.bound b
    rw [T.sub bw (Bnd.const _),T.const] at a
    rw [Real.dist_eq]
    exact a.trans_lt (half_lt_self he)
  · intro f g hf hg h
    apply Mean.limit_eq hf hg
    apply le
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact h _ (hT.nice_window x hd)

end
end Erdos508.Average
