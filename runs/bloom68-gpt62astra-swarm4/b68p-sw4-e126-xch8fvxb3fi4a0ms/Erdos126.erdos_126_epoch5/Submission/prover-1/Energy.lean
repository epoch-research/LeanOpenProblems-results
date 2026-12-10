import Submission.PairEnergy
import Submission.PrimeColor

/-! # Bounding the sum of projective log heights via signed residue counts -/

open Finset
namespace Erdos126
namespace Energy

noncomputable section

private def ind (P : Prop) : ℝ := if (Classical.propDecidable P |> @decide P) then 1 else 0

@[simp] private lemma ind_true (P : Prop) (h : P) : ind P = 1 := by
  simp [ind, h]
@[simp] private lemma ind_false (P : Prop) (h : ¬P) : ind P = 0 := by
  simp [ind, h]
private lemma ind_nonneg (P : Prop) : 0 ≤ ind P := by
  by_cases h : P <;> simp [h]
private lemma ind_le_one (P : Prop) : ind P ≤ 1 := by
  by_cases h : P <;> simp [h]
private lemma ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp_all

private def pairs (A : Finset ℕ) (F : ℕ → ℕ → ℝ) := ∑ a ∈ A, ∑ b ∈ A, F a b
private lemma pairs_le {A : Finset ℕ} {F G : ℕ → ℕ → ℝ}
    (h : ∀ a ∈ A, ∀ b ∈ A, F a b ≤ G a b) : pairs A F ≤ pairs A G := by
  exact sum_le_sum fun a ha => sum_le_sum (h a ha)
private lemma pairs_add (A : Finset ℕ) (F G : ℕ → ℕ → ℝ) :
    pairs A (fun a b => F a b + G a b) = pairs A F + pairs A G := by
  simp [pairs, sum_add_distrib]
private lemma pairs_sub (A : Finset ℕ) (F G : ℕ → ℕ → ℝ) :
    pairs A (fun a b => F a b - G a b) = pairs A F - pairs A G := by
  simp [pairs, sum_sub_distrib]
private lemma pairs_sum {ι : Type*} (A : Finset ℕ) (t : Finset ι) (F : ι → ℕ → ℕ → ℝ) :
    pairs A (fun a b => ∑ i ∈ t, F i a b) = ∑ i ∈ t, pairs A (F i) := by
  unfold pairs
  calc
    _ = ∑ a ∈ A, ∑ i ∈ t, ∑ b ∈ A, F i a b := by congr! 1; exact sum_comm
    _ = _ := sum_comm
private lemma pairs_mul (A : Finset ℕ) (c : ℝ) (F : ℕ → ℕ → ℝ) :
    pairs A (fun a b => c * F a b) = c * pairs A F := by simp [pairs, mul_sum]

private def defect (q a b : ℕ) : ℝ :=
  ind ((a : ZMod q) = b) - ind ((a : ZMod q) = -b)
private def active (q a b : ℕ) : ℝ :=
  ind ((a : ZMod q) = -b ∧ (a : ZMod q) ≠ -a)

private lemma fiber_dot {q : ℕ} [NeZero q] (A : Finset ℕ) (f g : ℕ → ZMod q) :
    pairs A (fun a b => ind (f a = g b)) =
      ∑ s : ZMod q, (∑ a ∈ A, ind (f a = s)) * (∑ b ∈ A, ind (g b = s)) := by
  classical
  have hc (a b : ℕ) : ind (f a = g b) = ∑ s : ZMod q, ind (f a = s) * ind (g b = s) := by
    rw [Finset.sum_eq_single (f a)]
    · by_cases h : f a = g b
      · simp [h]
      · simp [h, Ne.symm h]
    · intro s _ hs
      simp [hs.symm]
    · simp
  simp_rw [hc, pairs_sum, sum_mul_sum, pairs]

private lemma defect_nonneg {q : ℕ} (hq : q ≠ 0) (A : Finset ℕ) :
    0 ≤ pairs A (defect q) := by
  classical
  letI : NeZero q := ⟨hq⟩
  let v (s : ZMod q) := ∑ a ∈ A, ind ((a : ZMod q) = s)
  have hsum : (∑ s : ZMod q, v (-s)^2) = ∑ s : ZMod q, v s^2 :=
    Equiv.sum_comp (Equiv.neg (ZMod q)) (fun s => v s^2)
  have h (s : ZMod q) : (∑ b ∈ A, ind (-(b : ZMod q) = s)) = v (-s) := by
    simp [v, neg_eq_iff_eq_neg]
  unfold defect
  rw [pairs_sub, fiber_dot, fiber_dot]
  simp_rw [h]
  change 0 ≤ (∑ s : ZMod q, v s * v s) - ∑ s : ZMod q, v s * v (-s)
  have hineq : (2:ℝ)*(∑ s : ZMod q, v s * v (-s)) ≤ ∑ s : ZMod q, (v s^2 + v (-s)^2) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (v i - v (-i))]
  rw [sum_add_distrib, hsum] at hineq
  simp_rw [← sq]
  linarith

private lemma split_pairs (A : Finset ℕ) (c : ℕ → Bool) (F : ℕ → ℕ → ℝ) :
    pairs A (fun a b => if c a = c b then F a b else 0) =
      pairs (A.filter (fun a => c a = true)) F + pairs (A.filter (fun a => c a = false)) F := by
  classical
  simp_rw [pairs, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl; intro a _
  cases ha : c a <;> simp only [ha, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
    add_zero, zero_add] <;>
    (apply sum_congr rfl; intro b _; cases c b <;> rfl)

private lemma active_defect (p k a b : ℕ) (hp : p.Prime) :
    active (p^k) a b + defect (p^k) a b =
      if powerColor p a = powerColor p b then defect (p^k) a b else 0 := by
  classical
  by_cases hact : (a : ZMod (p^k)) = -a
  · have hiff : (a : ZMod (p^k)) = b ↔ (a : ZMod (p^k)) = -b := by
      constructor
      · intro h; exact hact.trans (congrArg Neg.neg h)
      · intro h; simpa using hact.trans (congrArg Neg.neg h)
    simp [active, defect, hiff, hact]
  · by_cases he : (a : ZMod (p^k)) = b
    · have hm : (a : ZMod (p^k)) ≠ -b := by rwa [← he]
      simp [active, hm, powerColor_eq hact he]
    · by_cases ho : (a : ZMod (p^k)) = -b
      · simp [active, defect, he, ho, hact, powerColor_ne hp.pos hact ho]
      · simp [active, defect, he, ho]

private lemma active_le_sides (p k : ℕ) (hp : p.Prime) (A : Finset ℕ) :
    pairs A (active (p^k)) ≤ pairs (A.filter (fun a => powerColor p a = true)) (defect (p^k))
      + pairs (A.filter (fun a => powerColor p a = false)) (defect (p^k)) := by
  classical
  rw [← split_pairs]
  have hpt : (fun a b => if powerColor p a = powerColor p b then defect (p^k) a b else 0) =
      fun a b => active (p^k) a b + defect (p^k) a b :=
    funext fun a => funext fun b => (active_defect p k a b hp).symm
  rw [hpt, pairs_add]
  linarith [defect_nonneg (pow_ne_zero k hp.ne_zero) A]

end
end Energy
end Erdos126
