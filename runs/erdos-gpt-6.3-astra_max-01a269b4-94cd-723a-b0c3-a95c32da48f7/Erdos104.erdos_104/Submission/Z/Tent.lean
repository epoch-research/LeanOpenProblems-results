import Submission.Z.Plane

noncomputable section
namespace Erdos104.Z
open Erdos104 D A M W T Filter Topology

-- Write a tent as a second difference of an absolute value.
private lemma tent_repr (x r y : ℝ) (hr : 0 ≤ r) :
    tent x r y = (|y-x+r| + |y-x-r|) / 2 - |y-x| := by
  unfold tent
  rcases le_total (y-x) (-r) with h | h
  · rw [abs_of_nonpos (show y-x ≤ 0 by linarith), max_eq_left (by linarith),
        abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring
  rw [abs_of_nonneg (show 0 ≤ y-x+r by linarith)]
  rcases le_total r (y-x) with h' | h'
  · rw [abs_of_nonneg (hr.trans h'), max_eq_left (by linarith),
        abs_of_nonneg (by linarith)]
    ring
  rw [max_eq_right (sub_nonneg.mpr (abs_le.mpr ⟨h,h'⟩)), abs_of_nonpos (sub_nonpos.mpr h')]
  ring

lemma tent_refine {x r h y : ℝ} (hh : 0 < h) (hr : h ≤ r) :
    tent x (r+h) y + tent x (r-h) y =
    2 * tent x r y + tent (x+r) h y + tent (x-r) h y := by
  rw [tent_repr _ _ _ (add_nonneg (hh.le.trans hr) hh.le),
      tent_repr _ _ _ (sub_nonneg.mpr hr), tent_repr _ _ _ (hh.le.trans hr),
      tent_repr _ _ _ hh.le, tent_repr _ _ _ hh.le]
  ring_nf

lemma tent_abs (x r y : ℝ) (h : 0 < r) : |tent x r y| ≤ r := by
  unfold tent
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le h.le (sub_le_self _ (abs_nonneg _))

lemma tent_cont (t : T.Time) {f : ℕ → ℝ} {c : ℝ} (h : Tendsto f t.U (𝓝 c)) (x r : ℝ) :
    Tendsto (fun i => tent x r (f i)) t.U (𝓝 (tent x r c)) := by
  exact tendsto_const_nhds.max (tendsto_const_nhds.sub (h.sub tendsto_const_nhds).abs)

lemma tent_dist (x r y y' : ℝ) : |tent x r y - tent x r y'| ≤ |y-y'| := by
  unfold tent
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (y-x) (y'-x)

lemma tent_iso (x r a b y : ℝ) : tent (a*x+b) (|a| * r) (a*y+b) = |a| * tent x r y := by
  unfold tent
  rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, mul_max_of_nonneg _ _ (abs_nonneg a),
      mul_zero, mul_sub]

lemma tent_sq (f : ℝ → ℝ) (h : MonotoneOn f (Set.Ici 0)) (hz : f 0 = 0)
    (hf : ∀ r h : ℝ, 0 < h → h ≤ r → f (r+h) + f (r-h) = 2*f r + 2*f h)
    {r : ℝ} (hr : 0 < r) : f r = f 1 * r^2 := by
  -- The recurrence with fixed step x determines all natural multiples.
  have scale (x : ℝ) (hx : 0 < x) (n : ℕ) : f (n * x) = f x * (n : ℝ)^2 := by
    induction n using Nat.twoStepInduction with
    | zero => simp [hz]
    | one => simp
    | more n ih ih' =>
      have ht : x ≤ ((n : ℝ)+1)*x := by
        rw [add_mul, one_mul]
        exact le_add_of_nonneg_left (by positivity)
      have H := hf _ _ hx ht
      push_cast at ih' ⊢
      rw [show ((n : ℝ)+1)*x+x = ((n : ℝ)+2)*x by ring,
          show ((n : ℝ)+1)*x-x = n*x by ring, ih, ih'] at H
      linarith only [H]
  -- Scale a positive rational by its denominator, and 1 by its numerator.
  have rat (q : ℚ) (hq : 0 < (q : ℝ)) : f q = f 1 * (q : ℝ)^2 := by
    have hp : 0 ≤ q.num := Rat.num_nonneg.mpr (by exact_mod_cast hq.le)
    have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have hm : (q.den : ℝ) * q = (q.num.toNat : ℝ) * 1 := by
      rw [Rat.cast_def, mul_div_cancel₀ _ hd, mul_one, ← Int.cast_natCast, Int.toNat_of_nonneg hp]
    have H := scale q hq q.den
    rw [hm, scale 1 zero_lt_one] at H
    apply mul_right_cancel₀ (pow_ne_zero 2 hd)
    rw [← H, ← mul_one (q.num.toNat : ℝ), ← hm]
    ring
  -- Any strict separation from the continuous quadratic persists on one
  -- side of r, contradicting the rational formula and monotonicity.
  have hc : Tendsto (fun t : ℝ => f 1 * t^2) (𝓝 r) (𝓝 (f 1 * r^2)) :=
    tendsto_const_nhds.mul (tendsto_id.pow 2)
  rcases lt_trichotomy (f r) (f 1 * r^2) with hl | he | hg
  · obtain ⟨l,u,⟨hlr,hru⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hc (Ioi_mem_nhds hl))
    obtain ⟨q,hq,hqr⟩ := exists_rat_btwn (max_lt hr hlr)
    obtain ⟨hq0,hlq⟩ := max_lt_iff.mp hq
    exfalso
    apply (h hq0.le hr.le hqr.le).not_gt
    rw [rat q hq0]
    exact hs ⟨hlq, hqr.trans hru⟩
  · exact he
  · obtain ⟨l,u,⟨hlr,hru⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hc (Iio_mem_nhds hg))
    obtain ⟨q,hrq,hqu⟩ := exists_rat_btwn hru
    have hq0 := hr.trans hrq
    exfalso
    apply (h hr.le hq0.le hrq.le).not_gt
    rw [rat q hq0]
    exact hs ⟨hlr.trans hrq, hqu⟩

end Erdos104.Z
