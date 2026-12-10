import Submission.ClusterDefs
import Submission.Pools184Counting

/-!
# Second moment for monochromatic channels

All averages are normalized sums over a finite function space. The joint
indicator for two supports is the indicator for their union, so disjoint
supports contribute zero covariance. The overlap bound includes the diagonal.
-/

namespace EG184.Routing.LabelSampling

open PoolSampling
open scoped BigOperators

noncomputable section

variable {Ω α J : Type*}

private theorem avMono [Fintype Ω] {f g : Ω → ℝ} (h : ∀ w, f w ≤ g w) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ ↦ h w) (Nat.cast_nonneg _)

private theorem avConst [Fintype Ω] [Nonempty Ω] (a : ℝ) : avg (fun _ : Ω ↦ a) = a := by
  have hp : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg, nsmul_eq_mul, hp, mul_div_cancel_left₀]

private theorem avSum [Fintype Ω] (R : Finset J) (f : J → Ω → ℝ) :
    avg (fun w ↦ ∑ i ∈ R, f i w) = ∑ i ∈ R, avg (f i) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

private theorem avAdd [Fintype Ω] (f g : Ω → ℝ) :
    avg (fun w ↦ f w + g w) = avg f + avg g := by simp [avg, Finset.sum_add_distrib, add_div]

private theorem avSub [Fintype Ω] (f g : Ω → ℝ) :
    avg (fun w ↦ f w - g w) = avg f - avg g := by simp [avg, Finset.sum_sub_distrib, sub_div]

private theorem avScale [Fintype Ω] (a : ℝ) (f : Ω → ℝ) :
    avg (fun w ↦ a * f w) = a * avg f := by simp [avg, ← Finset.mul_sum, mul_div_assoc]

private theorem avProd [DecidableEq α] [Fintype α] (f : α → Label → ℝ) :
    avg (fun w : α → Label ↦ ∏ i, f i (w i)) = ∏ i, avg (f i) := by
  classical
  simp only [avg, ← Fintype.prod_sum, Fintype.card_fun, Nat.cast_pow, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ]

/-- Indicator of one specified label on the whole support. -/
def solid (A : Finset α) (l : Label) : (α → Label) → ℝ := indic (fun w ↦ ∀ i ∈ A, w i = l)

/-- The mean of `solid` under independent uniform labeling. -/
def weight (A : Finset α) : ℝ := (1/6 : ℝ)^A.card

private theorem labelCard : Fintype.card Label = 6 := by simp [Label, Col]

theorem avg_solid [DecidableEq α] [Fintype α] (A : Finset α) (l : Label) :
    avg (solid A l) = weight A := by
  classical
  let f (i : α) (j : Label) : ℝ := if i ∈ A then (if j = l then 1 else 0) else 1
  have h (w : α → Label) : solid A l w = ∏ i, f i (w i) := by
    simp only [f, solid, indic, Finset.prod_ite_mem_eq, Finset.prod_boole]
    split_ifs <;> rfl
  have hf (i : α) : avg (f i) = if i ∈ A then (1/6 : ℝ) else 1 := by
    change avg (fun j : Label ↦ if i ∈ A then (if j = l then (1:ℝ) else 0) else 1) = _
    by_cases hi : i ∈ A
    · simp only [if_pos hi, avg, Finset.sum_ite_eq', Finset.mem_univ, if_true, labelCard, Nat.cast_ofNat]
    · simp only [if_neg hi, avConst]
  calc
    _ = avg (fun w : α → Label ↦ ∏ i, f i (w i)) := congrArg avg (funext h)
    _ = ∏ i, avg (f i) := avProd f
    _ = weight A := by simp only [hf, Finset.prod_ite_mem_eq, Finset.prod_const, weight]

private theorem joint [DecidableEq α] [Fintype α] (A B : Finset α) (l : Label) :
    avg (fun w ↦ solid A l w * solid B l w) = weight (A ∪ B) := by
  rw [← avg_solid (A ∪ B) l]
  apply congrArg avg
  funext w
  have h : (∀ i ∈ A ∪ B, w i = l) ↔ (∀ i ∈ A, w i = l) ∧ (∀ i ∈ B, w i = l) :=
    Finset.forall_mem_union
  simp only [solid, indic, h]
  split_ifs <;> norm_num <;> tauto

open scoped Classical in
private theorem covariance_le [DecidableEq α] [Fintype α] (A B : Finset α) (l : Label) :
    avg (fun w ↦ solid A l w * solid B l w) - weight A * weight B ≤
      if ¬ Disjoint A B then 1 else 0 := by
  classical
  rw [joint]
  by_cases hd : Disjoint A B
  · simp [hd, weight, Finset.card_union_of_disjoint hd, pow_add]
  · simp only [hd, not_false_eq_true, if_true]
    have h1 : weight (A ∪ B) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h0 : 0 ≤ weight A * weight B := by dsimp [weight]; positivity
    linarith

/-- Number (as a real) of successful trials, with supports indexed by `R`. -/
def score (R : Finset J) (A : J → Finset α) (l : Label) (w : α → Label) : ℝ :=
  ∑ i ∈ R, solid (A i) l w

def meanScore (R : Finset J) (A : J → Finset α) : ℝ := ∑ i ∈ R, weight (A i)

private theorem avScore [DecidableEq α] [Fintype α] (R : Finset J) (A : J → Finset α) (l : Label) :
    avg (score R A l) = meanScore R A := by
  change avg (fun w ↦ ∑ i ∈ R, solid (A i) l w) = _
  rw [avSum R (fun i ↦ solid (A i) l)]
  simp only [meanScore, avg_solid]

private theorem avCentered [Fintype Ω] [Nonempty Ω] (X : Ω → ℝ) (m : ℝ) (h : avg X = m) :
    avg (fun w ↦ (X w - m)^2) = avg (fun w ↦ (X w)^2) - m^2 := by
  have he (w : Ω) : (X w - m)^2 = (X w)^2 - (2*m)*X w + m^2 := by ring
  simp_rw [he]
  rw [avAdd, avSub, avScale, avConst, h]
  ring

open scoped Classical in
/-- If each support meets at most `K` supports (including itself), the variance
is at most `R.card * K`. No independence is assumed for overlapping supports. -/
theorem variance_le [DecidableEq α] [Fintype α] (R : Finset J) (A : J → Finset α) (l : Label)
    (K : ℕ) (hK : ∀ i ∈ R, (R.filter (fun j ↦ ¬ Disjoint (A i) (A j))).card ≤ K) :
    avg (fun w ↦ (score R A l w - meanScore R A)^2) ≤ (R.card : ℝ) * K := by
  classical
  rw [avCentered _ _ (avScore R A l)]
  calc
    _ = ∑ i ∈ R, ∑ j ∈ R,
        (avg (fun w ↦ solid (A i) l w * solid (A j) l w) - weight (A i) * weight (A j)) := by
      simp only [score, meanScore, pow_two, Finset.sum_mul_sum, avSum, Finset.sum_sub_distrib]
    _ ≤ ∑ i ∈ R, ∑ j ∈ R, (if ¬ Disjoint (A i) (A j) then (1:ℝ) else 0) := by
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ covariance_le (A i) (A j) l
    _ ≤ ∑ _i ∈ R, (K : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.sum_boole]
      exact_mod_cast hK i hi
    _ = _ := by simp [nsmul_eq_mul]

/-- Chebyshev bound for a rich batch of channels of support size at most 3. -/
theorem port_tail [DecidableEq α] [Fintype α] {N D : ℕ} (hN : 0 < N)
    (R : Finset J) (A : J → Finset α) (l : Label) (hR : R.card = 4096 * N)
    (hA : ∀ i ∈ R, (A i).card ≤ 3)
    (hK : open scoped Classical in ∀ i ∈ R, (R.filter (fun j ↦ ¬ Disjoint (A i) (A j))).card ≤ 3*D)
    (P : (α → Label) → Prop) (hP : ∀ w, P w → score R A l w < 4 * (N : ℝ)) :
    prob P ≤ 12288 * (D : ℝ) / N := by
  classical
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hm : (R.card : ℝ)/216 ≤ meanScore R A := calc
    _ = ∑ _i ∈ R, (1/216 : ℝ) := by simp [nsmul_eq_mul]; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        (1/216 : ℝ) = (1/6 : ℝ)^3 := by norm_num
        _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (hA i hi)
  have hm' : 4096 * (N : ℝ)/216 ≤ meanScore R A := by simpa [hR] using hm
  have hcmp (w) : (N : ℝ)^2 * indic P w ≤ (score R A l w - meanScore R A)^2 := by
    by_cases hp : P w
    · simp only [indic, if_pos hp, mul_one]
      have hgap : (N : ℝ) ≤ meanScore R A - score R A l w := by linarith only [hm', hP w hp, hNr]
      calc
        _ ≤ (meanScore R A - score R A l w)^2 := pow_le_pow_left₀ hNr.le hgap _
        _ = _ := by ring
    · simp [indic, hp, sq_nonneg]
  have hb : (N : ℝ)^2 * prob P ≤ (R.card : ℝ) * (3 * D : ℕ) := calc
    _ = avg (fun w ↦ (N : ℝ)^2 * indic P w) := (avScale _ _).symm
    _ ≤ _ := avMono hcmp
    _ ≤ _ := variance_le R A l (3*D) hK
  calc
    prob P ≤ (R.card : ℝ) * (3*D : ℕ) / (N : ℝ)^2 := (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm (prob P)]; exact hb)
    _ = _ := by rw [hR]; push_cast; field_simp; ring

/-- A family of bad events of total probability less than one can all be avoided. -/
theorem avoid_all [Fintype Ω] [Nonempty Ω] [Fintype J] (P : J → Ω → Prop)
    (h : ∑ j, prob (P j) < 1) : ∃ w, ∀ j, ¬ P j w := by
  classical
  by_contra! hn
  have hone (w : Ω) : 1 ≤ ∑ j, indic (P j) w := by
    obtain ⟨j, hj⟩ := hn w
    calc
      (1 : ℝ) = indic (P j) w := by simp [indic, hj]
      _ ≤ ∑ i, indic (P i) w := Finset.single_le_sum (f := fun i ↦ indic (P i) w)
        (fun _ _ ↦ by unfold indic; split <;> norm_num) (Finset.mem_univ j)
  exact h.not_ge (calc
    1 = avg (fun _ : Ω ↦ 1) := (avConst _).symm
    _ ≤ _ := avMono hone
    _ = _ := avSum _ _)

end
end EG184.Routing.LabelSampling
