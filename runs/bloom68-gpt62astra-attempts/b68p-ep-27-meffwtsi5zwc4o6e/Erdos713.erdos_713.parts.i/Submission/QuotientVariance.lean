import Submission.QuotientMass

/-! Two replacements of a block entry control the edge mass lost by thresholding.
Errors from different target fibres must be summed *before* using row closeness. -/
namespace E713.Quotient
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {X I : Type*} [Fintype X] [Fintype I] {G : SimpleGraph X}

def drift (G : SimpleGraph X) (x x' y : X) := |entry G x y - entry G x' y|

def err (G : SimpleGraph X) (A B : Finset X) := mass A A (fun x x' => ∑ y ∈ B, drift G x x' y)

theorem err_nonneg (A B : Finset X) : 0 ≤ err G A B := mass_nonneg _ _ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)

theorem drift_sum [DecidableEq X] (x x' : X) : ∑ y, drift G x x' y = ((symmDiff (nb G x) (nb G x')).card : ℝ) := by
  calc ∑ y, drift G x x' y = ∑ y, if y ∈ symmDiff (nb G x) (nb G x') then (1:ℝ) else 0 := by
         apply sum_congr rfl; intro y _; by_cases h : G.Adj x y <;> by_cases h' : G.Adj x' y <;>
           simp [drift,entry,h,h',mem_symmDiff,nb]
       _ = _ := by simp

private theorem step (x y x' y' : X) : entry G x y * (1 - entry G x' y') ≤ drift G x x' y + drift G y y' x' := by
  unfold drift; rw [entry_symm G y x',entry_symm G y' x']; unfold entry; split_ifs <;> norm_num

theorem edge_miss (A B : Finset X) : mass A B (entry G)*miss G A B ≤ B.card*err G A B + A.card*err G B A := by
  calc _ = mass A B (fun x y => mass A B (fun x' y' => entry G x y * (1-entry G x' y'))) := by
            simp_rw [mass_lmul]; exact (mass_rmul ..).symm
       _ ≤ mass A B (fun x y => mass A B (fun x' y' => drift G x x' y + drift G y y' x')) := by
            apply mass_mono; intro x _ y _; exact mass_mono _ _ fun x' _ y' _ => step ..
       _ = mass A B (fun x y => B.card* ∑ x' ∈ A, drift G x x' y) +
           mass A B (fun _ y => mass A B (fun x' y' => drift G y y' x')) := by
            simp_rw [mass_add, mass_fst]
       _ = _ := by
         rw [mass_lmul,mass_snd]; congr 1
         · congr 1; unfold mass err; apply sum_congr rfl; intro x _; exact sum_comm
         · congr 1; unfold err mass; apply sum_congr rfl; intro y _; exact sum_comm

theorem nondense_loss (A B : Finset X) {R : ℝ} (hR : 0 < R)
    (a : R/2 ≤ A.card) (b : R/2 ≤ B.card) (a' : (A.card : ℝ) ≤ 2*R) (b' : (B.card : ℝ) ≤ 2*R)
    (hd : ¬Dense G A B) : R * mass A B (entry G) ≤ 8000000 * (err G A B + err G B A) := by
  have ml := (mul_le_mul a b (by positivity) (by positivity)).trans (le_of_lt (lt_of_not_ge hd))
  have e0 := mass_nonneg A B (entry_nonneg G)
  have h := mul_le_mul_of_nonneg_left ml e0
  have e := edge_miss (G := G) A B
  have eu := add_le_add (mul_le_mul_of_nonneg_right b' (err_nonneg (G := G) A B)) (mul_le_mul_of_nonneg_right a' (err_nonneg (G := G) B A))
  apply le_of_mul_le_mul_left (a := R) _ hR; nlinarith only [h, e.trans eu]

theorem total_err [DecidableEq X] (C : I → Finset X) (dis : ∀ i j, i ≠ j → Disjoint (C i) (C j)) {D U : ℝ} (hD : 0 ≤ D)
    (hc : ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, ((symmDiff (nb G x) (nb G y)).card : ℝ) ≤ D)
    (hu : ∀ i, ((C i).card : ℝ) ≤ U) : ∑ i, ∑ j, err G (C i) (C j) ≤ U*(cover C).card*D := by
  calc _ ≤ ∑ i, ((C i).card : ℝ)*U*D := by
          apply sum_le_sum; intro i _
          unfold err; rw [sum_mass]
          calc _ ≤ mass (C i) (C i) (fun _ _ => D) := by
                 apply mass_mono; intro x hx y hy; rw [← sum_cover C dis]
                 exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _).trans ((drift_sum ..).le.trans (hc i x hx y hy))
               _ = _ := mass_const ..
               _ ≤ _ := by gcongr; exact hu i
       _ = _ := by rw [← sum_mul,← sum_mul,card_cover C dis]; ring

end
end E713.Quotient
