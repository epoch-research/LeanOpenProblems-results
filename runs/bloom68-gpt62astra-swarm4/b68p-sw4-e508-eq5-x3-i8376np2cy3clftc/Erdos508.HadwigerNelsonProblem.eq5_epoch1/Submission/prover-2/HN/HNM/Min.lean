import Submission.HN.HNM.MinReduction
import Submission.HN.HNM.MinCover
import Submission.HN.HNM.MinEnergy
import Submission.HN.HNM.MinClear

/-! # Minimal closed supports exist for every measurable packing

Finite-area edge energies are weakly continuous on the bounded profiles. Exhaustion
by balls therefore makes feasibility closed, and the compact-support reduction applies.
-/
open Set MeasureTheory Filter Topology

namespace HNM.Profiles
noncomputable section

def ballWindow (n : ℕ) : Window where
  carrier := Metric.ball 0 (n : ℝ)
  meas := Metric.isOpen_ball.measurableSet
  finite := measure_ball_lt_top.ne

theorem Window.cut_pos (B : Window) (w : Coord) (x : ℂ) :
    0 < B.cut w x ↔ x ∈ B.carrier ∧ x ∈ w.positive := by
  by_cases h : x ∈ B.carrier <;> simp [Window.cut, Window.mask, h, Coord.positive]

theorem Window.energy_zero_iff (B : Window) (S : CircleLaw) (w : Coord) :
    B.energy S w = 0 ↔ Clear S {x | 0 < B.cut w x} :=
  avg_energy_zero_iff S (B.cut_meas w) (B.cut_int w) (B.norm_cut w) (B.cut_nonneg w)

theorem clear_iff_windows (S : CircleLaw) (w : Coord) :
    Clear S w.positive ↔ ∀ n, (ballWindow n).energy S w = 0 := by
  constructor
  · intro h n
    apply ((ballWindow n).energy_zero_iff S w).2
    filter_upwards [h] with u hu
    filter_upwards [hu] with x hx
    exact fun ⟨ha,hb⟩ => hx ⟨((ballWindow n).cut_pos w x).1 ha |>.2, ((ballWindow n).cut_pos w _).1 hb |>.2⟩
  · intro h
    have hc (n : ℕ) := ((ballWindow n).energy_zero_iff S w).1 (h n)
    filter_upwards [ae_all_iff.2 hc] with u hu
    filter_upwards [ae_all_iff.2 hu] with x hx
    intro ⟨ha,hb⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max (dist x 0) (dist (x+u) 0))
    have hxB : x ∈ (ballWindow n).carrier := (le_max_left _ _).trans_lt hn
    have hyB : x + u ∈ (ballWindow n).carrier := (le_max_right _ _).trans_lt hn
    exact hx n ⟨((ballWindow n).cut_pos w _).2 ⟨hxB, ha⟩, ((ballWindow n).cut_pos w _).2 ⟨hyB, hb⟩⟩

theorem isClosed_clear (S : CircleLaw) : IsClosed {w : Coord | Clear S w.positive} := by
  simp_rw [clear_iff_windows, ofPred_forall]
  exact isClosed_iInter fun n => isClosed_eq ((ballWindow n).continuous_energy S) continuous_const

theorem isClosed_feasible (S : CircleLaw) (k : ℕ) : IsClosed (feasible S k) := by
  apply (isClosed_covers k).inter
  change IsClosed {w : Profile k | ∀ i, Clear S (w i).positive}
  simp only [ofPred_forall]
  apply isClosed_iInter
  intro i
  have hi : Continuous (fun w : Profile k => w i) := continuous_apply i
  exact (isClosed_clear S).preimage hi

theorem isCompact_feasible (S : CircleLaw) (k : ℕ) : IsCompact (feasible S k) :=
  (isClosed_feasible S k).isCompact

end
end HNM.Profiles

namespace HNM

/-- A packing can be replaced by one whose closed support tuple admits no further open deletion. -/
theorem minimal_exists {S : CircleLaw} {k : ℕ} (P : Pack S k) :
    ∃ (F : Fin k → Set ℂ) (Q : Pack S k), (∀ i, IsClosed (F i)) ∧ Supported Q F ∧ Minimal (S := S) F :=
  Profiles.minimal_exists_of_compact P (Profiles.isCompact_feasible S k)

end HNM
