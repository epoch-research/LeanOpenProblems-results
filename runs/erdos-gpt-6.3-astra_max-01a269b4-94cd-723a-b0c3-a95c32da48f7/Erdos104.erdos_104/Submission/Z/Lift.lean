import Submission.Z.Bounds
import Submission.Z.Tent
noncomputable section
namespace Erdos104.Z
open Erdos104 D A M W T Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {f₂ : Pay}

theorem ray_sum (l : Line z) (x r : ℝ) (f₂ : Pay) (i : ℕ) (hl : l.seq i ∈ (z.atI i).L) :
    (∑ t ∈ (z.atI i).L, ray l x r f₂ i t) = ∑ p ∈ row (z.atI i).P (l.seq i),
      tent x r ((z.atI i).X p) * f₂ (parent i) p := by
  let s := (z.atI i).L.filter fun t => t.1 ≠ (l.seq i).1
  have hs : s ⊆ (z.atI i).L := Finset.filter_subset _ _
  refine (Finset.sum_subset hs (f := ray l x r f₂ i) ?_).symm.trans ?_
  · intro t ht hn
    have he : t.1 = (l.seq i).1 := by_contra fun h => hn (Finset.mem_filter.mpr ⟨ht,h⟩)
    exact if_pos he
  refine Finset.sum_bij (fun t _ => (l.seq i,t)) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht,hne⟩ := Finset.mem_filter.mp ht
    exact mem_row.mpr ⟨mem_pairs.mpr ⟨hl,ht,hne.symm⟩,rfl⟩
  · intro t _ u _ he
    exact congrArg Prod.snd he
  · rintro ⟨u,t⟩ hp
    obtain ⟨hp,he⟩ := mem_row.mp hp
    change u = l.seq i at he
    subst u
    obtain ⟨_,ht,hne⟩ := mem_pairs.mp hp
    exact ⟨t,Finset.mem_filter.mpr ⟨ht,hne.symm⟩,rfl⟩
  · intro t ht
    exact if_neg (Finset.mem_filter.mp ht).2

theorem ray_support (l : Line z) (x r : ℝ) : ∃ H : ℝ, ∀ᶠ i in z.U,
    ∀ p ∈ row (z.atI i).P (l.seq i), tent x r ((z.atI i).X p) ≠ 0 →
      p ∈ (z.atI i).patch H ∧ |(z.atI i).b p.2| ≤ H := by
  obtain ⟨B,_,hb⟩ := l.b_abs
  let R := max B (r + |x|)
  refine ⟨giant a * (giant a * R), ?_⟩
  filter_upwards [z.good,hb] with i he hi
  rintro ⟨u,t⟩ hp hn
  obtain ⟨hp,hu⟩ := mem_row.mp hp
  change u = l.seq i at hu
  subst u
  have hx : |(z.atI i).X (l.seq i,t) - x| ≤ r := by
    by_contra! h
    exact hn (max_eq_left (sub_nonpos.mpr h.le))
  have hX : |(z.atI i).X (l.seq i,t)| ≤ R :=
    le_max_of_le_right (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hx))
  have hpt := View.x_bnd he hp (hi.trans (le_max_left _ _)) hX
  refine ⟨View.mem_patch.mpr ⟨hp,hpt.trans (le_mul_of_one_le_left
    ((norm_nonneg _).trans hpt) (giant_le a))⟩,?_⟩
  obtain ⟨hl,ht,hne⟩ := mem_pairs.mp hp
  have hflip : (t,l.seq i) ∈ (z.atI i).P := mem_pairs.mpr ⟨ht,hl,hne.symm⟩
  have ht' := View.line_bnd he hflip
  rw [View.turn] at ht'
  exact ht'.trans (mul_le_mul_of_nonneg_left hpt (zero_le_one.trans (giant_le a)))

theorem ray_loc (l : Line z) (x r : ℝ) (h : Bounded Y.s f₂) : Localized z (ray l x r f₂) := by
  obtain ⟨B,hB,hb⟩ := h
  obtain ⟨H,hs⟩ := ray_support l x r
  have hM : 0 < max H (|r| * B + 1) := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨_,hM,?_⟩
  filter_upwards [l.mem,hs,Y.t.inherit.eventually hb] with i hl hi hf t ht
  unfold ray
  split_ifs with he
  · simp [hM.le]
  have hp : (l.seq i,t) ∈ (z.atI i).P := mem_pairs.mpr ⟨hl,ht,Ne.symm he⟩
  constructor
  · have htent : |tent x r ((z.atI i).X (l.seq i,t))| ≤ |r| := by
      unfold tent
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le (abs_nonneg _) ((sub_le_self _ (abs_nonneg _)).trans (le_abs_self r))
    rw [abs_mul]
    exact (mul_le_mul htent (hf _ hp) (abs_nonneg _) (abs_nonneg _)).trans
      (le_max_of_le_right (le_add_of_nonneg_right zero_le_one))
  · intro hn
    exact (hi _ (mem_row.mpr ⟨hp,rfl⟩) (left_ne_zero_of_mul hn)).2.trans (le_max_left _ _)

theorem ray_val (l t : Line z) (x r : ℝ) (h : Bounded Y.s f₂) :
    t.val (ray l x r f₂) = if l.role = t.role then 0 else tent x r (l.inter t) *
      limU z.time (fun i => f₂ (parent i) (l.pair t i)) := by
  apply Tendsto.limUnder_eq
  split_ifs with he
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [l.fixed,t.fixed] with i hl ht
    simp only [Line.onL,ray,ht,hl,he,if_true]
  · have hf : Bd z.time (fun i => f₂ (parent i) (l.pair t i)) := by
      obtain ⟨B,_,hb⟩ := h
      refine ⟨B,?_⟩
      filter_upwards [Line.both he,Y.t.inherit.eventually hb] with i hp hi
      rw [Real.norm_eq_abs]
      exact hi _ hp
    refine ((tent_cont z.time (Line.abscissa he) x r).mul hf.tend).congr' ?_
    filter_upwards [l.fixed,t.fixed] with i hl ht
    simp only [Line.onL,ray,ht,hl,if_neg (Ne.symm he),Line.pair]

end Erdos104.Z
