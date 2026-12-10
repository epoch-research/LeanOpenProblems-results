import Submission.E101.Extract.RankTreeCover
import Submission.E101.Extract.RankTreePath

/-! # Extracting the comparable bottom leaves from the two bills

Normalize rank lengths by `L`, physical lengths by `D`. Young's inequality
on the large leaves is the weighted form of the Cauchy estimate; it permits
one common `v²/B` charge for both large leaves and the high diameter tail.
-/
namespace E101.RankTree
noncomputable section
open Finset

/-- The two bills use exactly the same disjoint partition. -/
structure Bills (Q : Node) (F : Finset Node) (v : Node → ℝ) (D γ C : ℝ) : Prop where
  quadratic : ∑ S ∈ F, (v S)^2 ≤ C*D^2
  path : γ*(Q.side*D) ≤ ∑ S ∈ F, S.side * v S

/-- Squared form of the `O(q √ε L D)` debit for all above-floor leaves
*combined*. Only the quadratic physical bill is used in this estimate. -/
theorem Cover.large_path_sq {e j : ℕ} {b w : Addr → ℝ} {d U ε : ℝ} {Q : Node} {F : Finset Node}
    (h : Cover e j b w d U ε Q F) {v : Node → ℝ} {C D : ℝ} (quad : ∑ S ∈ F, (v S)^2 ≤ C*D^2) :
    (∑ S ∈ F.filter (fun S => j+e < S.lev), S.side * v S)^2 ≤ (loss e ε * (Q.side:ℝ)^2) * (C*D^2) := by
  let A := F.filter fun S => j+e < S.lev
  have q : ∑ S ∈ A, (v S)^2 ≤ C*D^2 := (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    (fun S _ _ => sq_nonneg (v S))).trans quad
  exact (sum_mul_sq_le_sq_mul_sq A (fun S => (S.side:ℝ)) v).trans (mul_le_mul h.large q
    (sum_nonneg fun S _ => sq_nonneg (v S)) ((sum_nonneg fun S _ => sq_nonneg (S.side:ℝ)).trans h.large))

/-- `k/L`, with the absolute **floor exponent**, not the depth of the tree. -/
def step (floor : ℕ) (Q : Node) : ℝ := (2:ℝ)^floor / Q.side

/-- Closed comparison band; `σ = (k/L)D` in the application. -/
def band (F : Finset Node) (floor : ℕ) (v : Node → ℝ) (σ a B : ℝ) :=
  F.filter fun S => S.lev = floor ∧ a*σ ≤ v S ∧ v S ≤ B*σ

private theorem young {B : ℝ} (hB : 0 < B) (u v : ℝ) : u*v ≤ (B/4)*u^2 + B⁻¹*v^2 := by
  apply le_of_mul_le_mul_right (a := B) _ hB
  rw [add_mul, mul_right_comm (B⁻¹), inv_mul_cancel₀ hB.ne', one_mul]
  nlinarith only [sq_nonneg (B*u-2*v)]

/-- Quantitative two-bill endpoint. For example take `B = 4 C / γ` and
then make `ε` small enough that `B loss ≤ γ`. The count is in units of
`(L/k)²`, not just a positive total rank or physical area. -/
theorem Cover.count_of_bills {e j : ℕ} {b w : Addr → ℝ} {d U ε : ℝ} {Q : Node} {F : Finset Node}
    (cover : Cover e j b w d U ε Q F) {v : Node → ℝ} {D γ C B : ℝ}
    (bill : Bills Q F v D γ C) (hD : 0 < D) (hγ : 0 < γ) (hB : 0 < B)
    (high : 4*C ≤ γ*B) (small : B * loss e ε ≤ γ) :
    γ/(4*B) * ((Q.side:ℝ)/(2:ℝ)^(j+e))^2 ≤
      (band F (j+e) v (step (j+e) Q * D) (γ/4) B).card := by
  classical
  let floor := j+e
  let h := step floor Q
  let K := band F floor v (h*D) (γ/4) B
  let u := fun S : Node => (S.side:ℝ)/Q.side
  let z := fun S => v S / D
  have hL : (0:ℝ) < Q.side := Nat.cast_pos.mpr Q.side_pos
  have hh : 0 < h := by dsimp [h,step]; positivity
  have unit (A : Finset Node) : ∑ S ∈ A, (u S)^2 = (∑ S ∈ A, (S.side:ℝ)^2)/(Q.side:ℝ)^2 := by
    simp only [u,div_pow,sum_div]
  have nu : ∑ S ∈ F, (u S)^2 = 1 := by
    rw [unit,show (∑ S ∈ F, (S.side:ℝ)^2) = (Q.side:ℝ)^2 by exact_mod_cast cover.tree.partition.area,
      div_self (pow_ne_zero _ hL.ne')]
  have large : ∑ S ∈ F.filter (fun S => floor < S.lev), (u S)^2 ≤ loss e ε := by
    rw [unit,div_le_iff₀ (sq_pos_of_pos hL)]; exact cover.large
  have nz : ∑ S ∈ F, (z S)^2 ≤ C := by
    simpa only [z,div_pow,← sum_div,div_le_iff₀ (sq_pos_of_pos hD)] using bill.quadratic
  have lower : γ ≤ ∑ S ∈ F, u S*z S := by
    simp only [u,z,div_mul_div_comm,← sum_div,le_div_iff₀ (mul_pos hL hD)]; exact bill.path
  have price (S : Node) (hs : S ∈ F) : u S*z S ≤ γ/4*(u S)^2 + B⁻¹*(z S)^2 +
      B/4*(if floor < S.lev then (u S)^2 else 0) + (if S ∈ K then B*h^2 else 0) := by
    have p₁ : 0 ≤ γ/4*(u S)^2 := by positivity
    have p₂ : 0 ≤ B⁻¹*(z S)^2 := by positivity
    have p₃ : 0 ≤ (if S ∈ K then B*h^2 else 0) := by positivity
    by_cases above : floor < S.lev
    · rw [if_pos above]; linarith only [young hB (u S) (z S),p₁,p₃]
    have eqn : S.lev = floor := le_antisymm (le_of_not_gt above) (cover.tree.terminal hs).2.1
    have hu : u S = h := by simp only [u,h,step,Node.side,Nat.cast_pow,Nat.cast_ofNat,eqn]
    have mem : S ∈ K ↔ γ/4*h ≤ z S ∧ z S ≤ B*h := by
      simp only [K,band,mem_filter,hs,eqn,true_and,z,le_div_iff₀ hD,div_le_iff₀ hD,mul_assoc]
    rw [if_neg above,mul_zero,add_zero,hu]
    by_cases low : γ/4*h ≤ z S
    · by_cases high' : z S ≤ B*h
      · rw [if_pos (mem.mpr ⟨low,high'⟩)]
        rw [hu] at p₁; nlinarith only [mul_le_mul_of_nonneg_left high' hh.le,p₁,p₂]
      · rw [if_neg (fun hmem => high' (mem.mp hmem).2),add_zero]
        have hz := (mul_pos hB hh).le.trans (le_of_not_ge high')
        have tail : h*z S ≤ B⁻¹*(z S)^2 := by
          rw [← div_eq_inv_mul,le_div_iff₀ hB]
          nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge high') hz]
        rw [hu] at p₁; linarith only [tail,p₁]
    · rw [if_neg (fun hmem => low (mem.mp hmem).1),add_zero]
      nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge low) hh.le,p₂]
  have debit := lower.trans (sum_le_sum price)
  have hK : K ⊆ F := filter_subset ..
  simp only [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hK,
    sum_const,nsmul_eq_mul,nu,mul_one] at debit
  have paid : B⁻¹*C ≤ γ/4 := by rw [← div_eq_inv_mul,div_le_iff₀ hB]; linarith only [high]
  have keep : γ/4 ≤ (K.card:ℝ)*(B*h^2) := by
    linarith only [debit,paid,mul_le_mul_of_nonneg_left nz (inv_nonneg.mpr hB.le),
      mul_le_mul_of_nonneg_left large (show 0 ≤ B/4 by positivity),small]
  calc
    _ = (γ/4)/(B*h^2) := by dsimp [h,step,floor]; field_simp
    _ ≤ _ := (div_le_iff₀ (mul_pos hB (sq_pos_of_pos hh))).mpr keep

end
end E101.RankTree
