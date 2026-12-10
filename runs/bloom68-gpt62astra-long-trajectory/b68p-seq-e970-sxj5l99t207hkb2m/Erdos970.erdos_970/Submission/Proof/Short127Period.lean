import Submission.Proof.Short127Weights
import Submission.Proof.Short127Mean

/-! # Exact mean removed before any variation loss -/
namespace Erdos970.Research.Short127
open Finset ClassSmooth126
noncomputable section

/-- Complete periods vanish, uniformly in the *start* of the prefix. -/
theorem period_prefix {D : ℕ} [NeZero D] (f : ZMod D → ℂ) (hf : ∀ x, ‖f x‖≤1) (p n : ℕ) :
    let μ := (∑ x, f x)/(D:ℂ)
    ‖∑ i ∈ range n, (f ((p:ZMod D)+i)-μ)‖ ≤ 2*D := by
  let μ := (∑ x, f x)/(D:ℂ)
  have one : ‖μ‖ ≤ 1 := by
    rw [norm_div,Complex.norm_natCast,div_le_one (Nat.cast_pos.mpr (NeZero.pos D))]
    exact (norm_sum_le_of_le _ (fun i _ => hf i)).trans_eq (by simp)
  let z := fun i : ℕ => f ((p:ZMod D)+i)-μ
  have full : ∑ i ∈ range D, z i = 0 := by
    dsimp only [z]; rw [sum_sub_distrib,range_cast D (fun x => f ((p:ZMod D)+x)),show (∑ x, f ((p:ZMod D)+x)) = ∑ x, f x from Equiv.sum_comp (Equiv.addLeft (p:ZMod D)) f]
    simp only [sum_const,card_range,nsmul_eq_mul,μ]; field_simp [Nat.cast_ne_zero.mpr (NeZero.ne D)]; ring
  change ‖∑ i ∈ range n, z i‖ ≤ _
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases lo : n<D
    · calc _ ≤ ∑ _i ∈ range n, (2:ℝ) := norm_sum_le_of_le _ fun i _ => (norm_sub_le ..).trans (by linarith [hf ((p:ZMod D)+i)])
           _ ≤ _ := by simp only [sum_const,card_range,nsmul_eq_mul]; linarith [show (n:ℝ)≤D by exact_mod_cast lo.le]
    · have split : D+(n-D)=n := by omega
      have per (i : ℕ) : z (D+i)=z i := by simp [z]
      rw [← split,sum_range_add,full,zero_add]; simp_rw [per]
      exact ih (n-D) (by have := NeZero.pos D; omega)

/-- Unnormalized comparison, valid with no divisibility or alignment between `P` and `D`.
The exact mean multiplies the full discrete oscillating sum. -/
theorem center_error {D P : ℕ} [NeZero D] (pp : 0<P) (f : ZMod D → ℂ) (hf : ∀ x, ‖f x‖≤1)
    (w : ℕ → ℂ) {V : ℝ} (vp : 0≤V) (hu : ∀ i, ‖w i‖≤1) (hd : ∀ i, ‖w (i+1)-w i‖ ≤ V/P) (A : ℝ) :
    let μ := (∑ x, f x)/(D:ℂ); let y := fun i => w i*oscill P A i
    ‖(∑ i ∈ range P, f ((P:ZMod D)+i)*y i)-μ*∑ i ∈ range P, y i‖ ≤
      (1+V+8*|A|/P)*(2*D) := by
  let μ := (∑ x, f x)/(D:ℂ); let y := fun i => w i*oscill P A i
  have eqn : (∑ i ∈ range P, f ((P:ZMod D)+i)*y i)-μ*∑ i ∈ range P, y i =
      ∑ i ∈ range P, y i*(f ((P:ZMod D)+i)-μ) := by rw [mul_sum,← sum_sub_distrib]; apply sum_congr rfl; intros; ring
  dsimp only; change ‖_ - μ*∑ i ∈ range P, y i‖ ≤ _; rw [eqn]
  have yu i : ‖y i‖≤1 := by simpa [y,oscill] using hu i
  have dy i : ‖y (i+1)-y i‖ ≤ V/P+8*|A|/(P:ℝ)^2 := by
    apply (prod_diff _ _ _ _ (hu _) (by simp [oscill])).trans
    linarith only [oscill_diff pp A i,hd i]
  apply (abel y _ (by positivity : 0≤V/P+8*|A|/(P:ℝ)^2) (by positivity) (yu _) (fun i _ => dy i) (fun j _ => period_prefix f hf P j)).trans_eq
  field_simp; ring

end
end Erdos970.Research.Short127
