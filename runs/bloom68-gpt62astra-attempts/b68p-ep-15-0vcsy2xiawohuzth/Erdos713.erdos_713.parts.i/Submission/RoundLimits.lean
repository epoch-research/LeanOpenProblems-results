import Submission.RoundPaths

/-! # Vanishing flag and two-path error ratios at equality -/
namespace E713.Round
open Finset SimpleGraph Filter Topology Normalize
open scoped Classical
noncomputable section

lemma flag_scale (n : ℕ) (a : ℝ) : Real.sqrt n * a / (n:ℝ)^2 = a / size32 n := by
  by_cases z : n = 0
  · simp [z,size32]
  have np : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero z
  apply (div_eq_div_iff (by positivity) (ne_of_gt (mul_pos np (Real.sqrt_pos.mpr np)))).mpr
  calc Real.sqrt n * a * ((n:ℝ)*Real.sqrt n) = a*(n:ℝ)*(Real.sqrt n)^2 := by ring
       _ = _ := by rw [Real.sq_sqrt np.le]; ring

/-- A sandwich with a zero lower bound, for nonnegative counts. -/
lemma squeeze_zero {a b : ℕ → ℝ} (nn : ∀ i, 0 ≤ a i) (upper : ∀ᶠ i in atTop, a i ≤ b i)
    (lim : Tendsto b atTop (𝓝 0)) : Tendsto a atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim (.of_forall nn) upper

/-- Simultaneous consequences of the reciprocal slack and the second moment.
The trim is the same constant for the entire sequence. -/
theorem statistics {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {G : ∀ i, SimpleGraph (Fin (n i))}
    (L : ∀ i, Layout (G i)) {D : ℝ} (trim : ∀ i, DegTrim D (G i)) (edges : EdgeLimit n G)
    (err : Tendsto (fun i => (layoutErr (L i) : ℝ)/(n i:ℝ)^2) atTop (𝓝 0))
    (var : Tendsto (fun i => variance (G i)/(n i:ℝ)^2) atTop (𝓝 0)) :
    Tendsto (fun i => dev (G i)/size32 (n i)) atTop (𝓝 0) ∧
    Tendsto (fun i => ((offSize (L i)).card : ℝ)/size32 (n i)) atTop (𝓝 0) ∧
    Tendsto (fun i => (tailMass (G i) 4 : ℝ)/(n i:ℝ)^2) atTop (𝓝 0) ∧
    Tendsto (fun i => (nonFour (G i) : ℝ)/(n i:ℝ)^2) atTop (𝓝 0) := by
  let z i := ec (G i)/size32 (n i)
  let l i := (layoutErr (L i) : ℝ)/(n i:ℝ)^2
  let v i := variance (G i)/(n i:ℝ)^2
  let d i := dev (G i)/size32 (n i)
  let j i := ((offSize (L i)).card : ℝ)/size32 (n i)
  let t i := (tailMass (G i) 4 : ℝ)/(n i:ℝ)^2
  have hz : Tendsto z atTop (𝓝 1) := edges
  have hl : Tendsto l atTop (𝓝 0) := err
  have hv : Tendsto v atTop (𝓝 0) := var
  have hd : Tendsto d atTop (𝓝 0) := by
    apply squeeze_zero (a := d) (fun i => div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity : 0 ≤ size32 (n i)))
      (b := fun i => Real.sqrt (v i))
    · filter_upwards [hn.eventually_gt_atTop 0] with i hi
      have p : 0 < (n i:ℝ) := Nat.cast_pos.mpr hi
      apply (div_le_iff₀ (mul_pos p (Real.sqrt_pos.mpr p))).mpr
      change dev (G i) ≤ Real.sqrt (variance (G i)/(n i:ℝ)^2) * size32 (n i)
      rw [mul_comm]
      simpa only [Fintype.card_fin] using
        dev_le (G i) (by simpa only [Fintype.card_fin] using hi)
    · simpa using hv.sqrt
  have hj : Tendsto j atTop (𝓝 0) := by
    apply squeeze_zero (fun i => by dsimp [j]; positivity) (b := fun i => 30*(1 + l i + D*d i - z i))
    · filter_upwards [hn.eventually_gt_atTop 0] with i hi
      have p : 0 < (n i:ℝ)^2 := sq_pos_of_pos (Nat.cast_pos.mpr hi)
      have h := div_le_div_of_nonneg_right (saturation (L i) (trim i)) p.le
      simp only [rt,Fintype.card_fin, add_div, div_self p.ne',
        show ∀ a c : ℝ, a / 30 / c = (a/c)/30 by intros; ring,
        mul_assoc D, mul_div_assoc D, flag_scale] at h
      dsimp only [j,l,d,z]; linarith only [h]
    · have h := tendsto_const_nhds.mul (((tendsto_const_nhds.add hl (a := (1:ℝ))).add (tendsto_const_nhds.mul hd (a := D))).sub hz) (a := (30:ℝ))
      convert h using 2; norm_num
  have ht : Tendsto t atTop (𝓝 0) := by
    apply squeeze_zero (fun i => by dsimp [t]; positivity) (b := fun i => l i + D*j i)
    · apply Eventually.of_forall; intro i
      have h := div_le_div_of_nonneg_right (tail_le (L i) (trim i)) (sq_nonneg (n i:ℝ))
      rw [show ((offSize (L i)).card : ℝ) * (D * rt (Fin (n i))) = D*(Real.sqrt (n i)*((offSize (L i)).card : ℝ)) by
        simp only [rt,Fintype.card_fin]; ring, add_div,mul_div_assoc D,flag_scale] at h
      exact h
    · simpa using hl.add (tendsto_const_nhds.mul hj (a := D))
  refine ⟨hd,hj,ht,squeeze_zero (fun i => by positivity) (b := fun i => 24*(1-z i)+4*t i) ?_ ?_⟩
  · filter_upwards [hn.eventually_gt_atTop 0] with i hi
    have p : 0 < (n i:ℝ)^2 := sq_pos_of_pos (Nat.cast_pos.mpr hi)
    have h := div_le_div_of_nonneg_right (nonFour_le (G i)) p.le
    simpa only [rt,Fintype.card_fin,add_div,mul_div_assoc (24:ℝ),mul_div_assoc (4:ℝ),sub_div,div_self p.ne',flag_scale,z,t] using h
  · have h := (tendsto_const_nhds.mul (tendsto_const_nhds.sub hz (a := (1:ℝ))) (a := (24:ℝ))).add
      (tendsto_const_nhds.mul ht (a := (4:ℝ)))
    convert h using 2; norm_num

end
end E713.Round
