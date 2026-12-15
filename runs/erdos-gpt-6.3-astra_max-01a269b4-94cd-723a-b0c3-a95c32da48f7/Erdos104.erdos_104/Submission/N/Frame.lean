import Submission.N.Base

noncomputable section
namespace Erdos104.N
open Erdos104 D A M W T Z H P L B G Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {w : Crop z} {f : Pay} {l : Line z} {x r : ℝ}

abbrev supported (l t : Line z) (x r : ℝ) := l.role ≠ t.role ∧ tent x r (l.inter t) ≠ 0

theorem frame (hr : 0 < r) (hi : ∀ᶠ i in z.U, ∀ p ∈ row (z.atI i).P (l.seq i),
    tent x r ((z.atI i).X p) ≠ 0 → p ∈ w.pulse.A i) (hf : Bounded w.pulse.s f)
    {q : Line z → ℝ} (hq : ∀ t : Line z, supported l t x r →
      Tendsto (fun i => f i (l.pair t i)) z.U (𝓝 (q t))) :
    ∃ u, Tendsto (frameSum l x r f) z.U (𝓝 u) ∧ Z.Sum (Z.cone l x r q) u := by
  obtain ⟨B,hB,hb⟩ := hf
  rw [show w.pulse.s.U = z.U from w.Ueq] at hb
  have hw : ∀ᶠ i in z.U, ∀ p ∈ row (z.atI i).P (l.seq i),
      |tent x r ((z.atI i).X p) * f i p| ≤ |tent x r ((z.atI i).X p)| * B := by
    filter_upwards [hi,hb] with i hi hb p hp
    by_cases hn : tent x r ((z.atI i).X p) = 0
    · rw [hn,zero_mul,abs_zero,zero_mul]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (hb p ((w.inside i).1 (Finset.mem_inter.mp (hi p hp hn)).2)) (abs_nonneg _)
  -- Freeze the pay at i rather than at the parent index of the original ray.
  let g : Cost := fun i => ray l x r (fun _ => f i) i
  have hloc : Localized z g := by
    obtain ⟨H,hs⟩ := ray_support l x r
    have hM : 0 < max H (r * B) := (mul_pos hr hB).trans_le (le_max_right _ _)
    refine ⟨_,hM,?_⟩
    filter_upwards [l.mem,hs,hw] with i hl hs hw t ht
    dsimp only [g,ray]
    split_ifs with he
    · simp [hM.le]
    have hp : (l.seq i,t) ∈ row (z.atI i).P (l.seq i) :=
      mem_row.mpr ⟨mem_pairs.mpr ⟨hl,ht,Ne.symm he⟩,rfl⟩
    exact ⟨(hw _ hp).trans (le_max_of_le_right
      (mul_le_mul_of_nonneg_right (tent_abs _ _ _ hr) hB.le)),
      fun hn => (hs _ hp (left_ne_zero_of_mul hn)).2.trans (le_max_left _ _)⟩
  refine ⟨massL z g,hloc.tend.congr' ?_,g,hloc,?_,rfl⟩
  · filter_upwards [l.mem] with i hl
    exact congrArg (· / (k i : ℝ)) (ray_sum l x r (fun _ => f i) i hl)
  intro t
  apply Tendsto.limUnder_eq
  unfold Z.cone
  split_ifs with he
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [l.fixed,t.fixed] with i hl ht
    simp only [Line.onL,g,ray,ht,hl,he,if_true]
  have ht := tent_cont z.time (Line.abscissa he) x r
  have hprod : Tendsto (fun i => tent x r ((z.atI i).X (l.pair t i)) * f i (l.pair t i))
      z.U (𝓝 (tent x r (l.inter t) * q t)) := by
    by_cases hn : tent x r (l.inter t) = 0
    · have hz := ht.abs.mul_const B
      rw [hn,abs_zero,zero_mul] at hz
      rw [hn,zero_mul]
      refine squeeze_zero_norm' ?_ hz
      filter_upwards [Line.both he,hw] with i hp hw
      rw [Real.norm_eq_abs]
      exact hw _ (mem_row.mpr ⟨hp,rfl⟩)
    exact ht.mul (hq t ⟨he,hn⟩)
  refine hprod.congr' ?_
  filter_upwards [l.fixed,t.fixed] with i hl ht'
  simp only [Line.onL,g,ray,ht',hl,if_neg (Ne.symm he),Line.pair]

theorem sample_limit (hi : ∀ᶠ i in z.U, ∀ p ∈ row (z.atI i).P (l.seq i),
    tent x r ((z.atI i).X p) ≠ 0 → p ∈ w.pulse.A i) {t : Line z} (hs : supported l t x r) :
    ∀ᶠ i in z.U, l.pair t i ∈ w.pulse.A i := by
  have ht := tent_cont z.time (Line.abscissa hs.1) x r
  filter_upwards [hi,Line.both hs.1,ht.eventually_ne hs.2] with i hi hp hn
  exact hi _ (mem_row.mpr ⟨hp,rfl⟩) hn

end Erdos104.N
