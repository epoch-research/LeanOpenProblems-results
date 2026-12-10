import Submission.Radial.Classification
import Submission.Radial.PoseMean
import Submission.Radial.PoseHilbert

/-! # Rigid motion of almost-unit pairs in arbitrary plane colorings

A single rigid motion can separate any bounded number of sufficiently nearly unit
pairs in any given proper finite coloring. No regularity of the site colors is assumed.
This uses finite additivity on readouts of real rigid frames; the continuous function
here is a radial *match probability*, not a pointwise approximation to a color class.
-/
namespace Erdos508.Radial
noncomputable section
open Finset

private def bit (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

private theorem bit_ub {A : Type*} (P : A → Prop) [DecidablePred P] : UB (fun x => bit (P x)) :=
  ⟨1, fun x => by by_cases h : P x <;> simp [bit, h]⟩

private theorem ub_sum {ι : Type*} (s : Finset ι) (f : ι → Frame → ℝ)
    (hf : ∀ i, UB (f i)) : UB (fun q => ∑ i ∈ s, f i q) := by
  choose C hC using hf
  exact ⟨∑ i ∈ s, C i, fun q => (norm_sum_le _ _).trans (sum_le_sum (fun i _ => hC i q))⟩

private theorem mass_sum (M : PoseMean) {ι : Type*} (s : Finset ι) (f : ι → Frame → ℝ)
    (hf : ∀ i, UB (f i)) : M.mass (fun q => ∑ i ∈ s, f i q) = ∑ i ∈ s, M.mass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, M.mass_const]
  | insert i s hi h => simp only [sum_insert hi, M.mass_add (hf i) (ub_sum s f hf), h]

/-- `r` is an oriented test displacement. -/
def matchMean {k : ℕ} (M : PoseMean) (c : ℂ → Fin k) (r : ℂ) : ℝ :=
  M.mass (fun q => bit (c q.1 = c (move r q).1))

private def siteName {k : ℕ} (c : ℂ → Fin k) (i : Fin k) : Frame → ℝ := fun q => bit (c q.1 = i)

private theorem sum_name {k : ℕ} (c : ℂ → Fin k) (p q : Frame) :
    (∑ i : Fin k, siteName c i p * siteName c i q) = bit (c p.1 = c q.1) := by
  classical
  rw [Finset.sum_eq_single (c p.1)]
  · by_cases he : c p.1 = c q.1 <;> simp [siteName, bit, he, Ne.symm]
  · intro j _ hj
    simp [siteName, bit, hj.symm]
  · simp

/-- One-site color correlation decomposes into a continuous radial function plus a
possible upward jump at the zero displacement. The formula is for the original coloring. -/
theorem exists_match_profile {k : ℕ} (M : PoseMean) (c : ℂ → Fin k) :
    ∃ K : ℝ → ℝ, Continuous K ∧ ∀ r : ℂ, r ≠ 0 → matchMean M c r = K ‖r‖ := by
  let T := Frames.action M
  let R := Frames.rot M
  let h (i : Fin k) := Frames.lift M (siteName c i) (bit_ub (fun q : Frame => c q.1 = i))
  have hr := Frames.hrot M
  have hi (u : Circle) (i : Fin k) : R u (h i) = h i :=
    Frames.rot_lift_fst M u (fun x => bit (c x = i)) _
  have hb (z : ℂ) (i : Fin k) : UB (fun q => siteName c i q * siteName c i (move z q)) := by
    refine ⟨1, fun q => ?_⟩
    by_cases h₁ : c q.1 = i <;> by_cases h₂ : c (move z q).1 = i <;> simp [siteName, bit, h₁, h₂]
  have he (z : ℂ) : matchMean M c z = ∑ i, inner ℝ (h i) (T.op z (h i)) := by
    change M.mass (fun q => bit (c q.1 = c (move z q).1)) = _
    simp_rw [← sum_name c _ (move z _)]
    rw [mass_sum M _ (fun i q => siteName c i q * siteName c i (move z q)) (hb z)]
    exact Finset.sum_congr rfl (fun i _ => (Frames.inner_action_lift M z _ _).symm)
  refine ⟨fun t => ∑ i, inner ℝ (T.cProj (h i)) (T.op (t : ℂ) (T.cProj (h i))), ?_, ?_⟩
  · exact continuous_finsetSum _ (fun i _ => (T.continuous_coeff_cProj _ _).comp Complex.continuous_ofReal)
  · intro z hz
    rw [he]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_eq_continuous_off_zero T R hr (fun u => hi u i) hz]
    exact coeff_eq_realLine_norm_of_rotation_fixed T R hr (h := T.cProj (h i))
      (fun u => by rw [← cProj_rotate T R hr, hi]) z

private def atPair {k : ℕ} (c : ℂ → Fin k) (x y : ℂ) (q : Frame) :=
  bit (c (move x q).1 = c (move y q).1)

private theorem mass_pair {k : ℕ} (M : PoseMean) (c : ℂ → Fin k) (x y : ℂ) :
    M.mass (atPair c x y) = matchMean M c (y-x) := by
  have e : atPair c x y = fun q => bit (c (move x q).1 = c (move (y-x) (move x q)).1) := by
    funext q
    have hg : (move (y-x) (move x q)).1 = (move y q).1 := by dsimp [move]; ring
    simp only [hg, atPair]
  rw [e]
  exact M.mass_move x (f := fun q => bit (c q.1 = c (move (y-x) q).1)) (bit_ub _)

/-- A finite number of sufficiently short *length errors* costs no extra name after
one common rigid motion. The tolerance can depend on the given arbitrary coloring and
the count of inexact pairs, but not their positions nor the number of exact unit edges. -/
theorem exists_pose_separating_near_units {k : ℕ} (c : ℂ → Fin k)
    (hc : ∀ x y : ℂ, dist x y = 1 → c x ≠ c y) (m : ℕ) :
    ∃ δ > (0:ℝ), ∀ x y : Fin m → ℂ, (∀ i, |dist (x i) (y i) - 1| < δ) →
      ∃ (p : ℂ) (u : Circle), ∀ i, c (p + (u:ℂ) * x i) ≠ c (p + (u:ℂ) * y i) := by
  classical
  obtain ⟨M⟩ := nonempty_poseMean
  obtain ⟨K, hK, hmean⟩ := exists_match_profile M c
  have h₁ : K 1 = 0 := by
    have e := hmean 1 one_ne_zero
    rw [norm_one] at e
    rw [← e, matchMean]
    calc
      _ = M.mass (fun _ => 0) := by
        apply congrArg M.mass
        funext q
        have hd : dist q.1 (move 1 q).1 = 1 := by simpa [move, dist_eq_norm'] using (mem_sphere_zero_iff_norm.mp q.2.property)
        exact if_neg (hc _ _ hd)
      _ = 0 := M.mass_const 0
  let ε : ℝ := ((m:ℝ) + 1)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨δ,hδ,hsmall⟩ := Metric.continuousAt_iff.mp (hK.continuousAt (x := 1)) ε hε
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro x y hxy
  have he (i : Fin m) : M.mass (atPair c (x i) (y i)) < ε := by
    rw [mass_pair, hmean, ← dist_eq_norm']
    · have h := hsmall (x := dist (x i) (y i)) (by rw [Real.dist_eq]; exact (hxy i).trans_le (min_le_left _ _))
      rw [Real.dist_eq, h₁, sub_zero] at h
      exact (le_abs_self _).trans_lt h
    · intro h
      have := (hxy i).trans_le (min_le_right _ _)
      simp [sub_eq_zero.mp h] at this
  by_contra! h
  let f (i : Fin m) := atPair c (x i) (y i)
  have hlo (q : Frame) : 1 ≤ ∑ i, f i q := by
    obtain ⟨j, hj⟩ := h q.1 q.2
    have hj' : f j q = 1 := if_pos hj
    rw [← hj']
    apply Finset.single_le_sum (fun i _ => ?_) (Finset.mem_univ j)
    dsimp [f, atPair, bit]
    split <;> norm_num
  have hb (i : Fin m) : UB (f i) := bit_ub _
  have e := M.mass_mono (f := fun _ => (1:ℝ)) ⟨1, by simp⟩ (ub_sum univ f hb) hlo
  rw [M.mass_const, mass_sum] at e
  · have hup := Finset.sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ => (he i).le)
    change (∑ i, M.mass (f i)) ≤ _ at hup
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hup
    have hm : 0 < (m:ℝ) + 1 := by positivity
    dsimp only [ε] at hup
    exact ((mul_inv_lt_iff₀ hm).mpr (by linarith : (m:ℝ) < 1 * (m+1))).not_ge (e.trans hup)
  · exact hb

end
end Erdos508.Radial
