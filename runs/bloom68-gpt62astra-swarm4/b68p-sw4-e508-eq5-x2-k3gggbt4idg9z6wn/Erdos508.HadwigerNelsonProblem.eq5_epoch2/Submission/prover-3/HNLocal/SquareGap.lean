import Submission.HNLocal.SquareGeometry

/-! Quantitative compact-circle versions of the closed-support exclusions. -/
namespace HNLocal.Square
open Set MeasureTheory Filter Metric Complex HNLocal.Trace
open scoped ENNReal Topology

variable {A B : Set ℝ} {S : Set ℂ} {p : ℂ}

/-- The phase image of the lifted essential support of a periodic stratum is compact.
Both endpoints of the closed fundamental interval are allowed here. -/
theorem compact_phase_ess (hp : Function.Periodic (fun t => t ∈ A) period) :
    IsCompact (phase '' ess A) := by
  have he : phase '' ess A = phase '' (Icc 0 period ∩ ess A) := by
    apply Subset.antisymm _ (image_mono inter_subset_right)
    rintro _ ⟨t,ht,rfl⟩
    let k := toIocDiv Real.two_pi_pos 0 t
    have hwin : t - k • period ∈ Ioc 0 period := by
      simpa only [k,toIocMod,zero_add] using toIocMod_mem_Ioc Real.two_pi_pos 0 t
    have hsup : t - k • period ∈ ess A := Eq.mpr ((ess_periodic hp).sub_zsmul_eq k) ht
    exact ⟨t-k • period,⟨⟨hwin.1.le,hwin.2⟩,hsup⟩,phase_periodic.sub_zsmul_eq k⟩
  rw [he]; exact (isCompact_Icc.inter_right (ess_isClosed A)).image continuous_phase

/-- A positive uniform margin from the unit-chord locus; this rules out arbitrarily close
contacts on the circle, not just coincidences on the chosen lifts. -/
theorem uniform_unit_gap (hp : Function.Periodic (fun t => t ∈ A) period)
    (h : ∀ s ∈ ess A, ∀ t ∈ ess A, dist (phase s) (phase t) ≠ 1) :
    ∃ ε > 0, ∀ s ∈ ess A, ∀ t ∈ ess A, ε ≤ |dist (phase s) (phase t) - 1| := by
  let K := phase '' ess A
  let f (q : ℂ × ℂ) : ℝ := |dist q.1 q.2 - 1|
  have hpos : ∀ q ∈ K ×ˢ K, 0 < f q := by
    rintro ⟨_,_⟩ ⟨⟨s,hs,rfl⟩,⟨t,ht,rfl⟩⟩
    exact abs_pos.2 (sub_ne_zero.mpr (h s hs t ht))
  by_cases hn : K.Nonempty
  · have hc := compact_phase_ess hp
    obtain ⟨q,hq,hmin⟩ := (hc.prod hc).exists_isMinOn (hn.prod hn) (f := f) (by dsimp [f]; fun_prop)
    exact ⟨f q,hpos q hq,fun s hs t ht => isMinOn_iff.1 hmin (_,_) ⟨⟨s,hs,rfl⟩,⟨t,ht,rfl⟩⟩⟩
  · exact ⟨1,one_pos,fun s hs => (hn ⟨_,s,hs,rfl⟩).elim⟩

/-- Positive distance from the `step`-translate itself in Euclidean chordal metric. -/
theorem uniform_step_gap (hp : Function.Periodic (fun t => t ∈ A) period)
    (h : ∀ s ∈ ess A, ∀ t ∈ ess A, dist (phase s) (phase t) ≠ 1) :
    ∃ ε > 0, ∀ s ∈ ess A, ∀ t ∈ ess A, ε ≤ dist (phase (s+step)) (phase t) := by
  obtain ⟨ε,hε,hbound⟩ := uniform_unit_gap hp h
  refine ⟨ε,hε,fun s hs t ht => (hbound s hs t ht).trans ?_⟩
  rw [← chord_step s]
  simpa only [dist_comm (phase t) (phase (s+step)), dist_comm (phase t) (phase s),
    dist_comm (phase (s+step)) (phase s)] using abs_dist_sub_le (phase t) (phase (s+step)) (phase s)

end HNLocal.Square
