import Submission.PathCapFamily
import Submission.PathCapCount

/-! # Simultaneous tuple and two-sided frame pruning with finite constants -/
namespace E571.PathCap
open SimpleGraph Finset
noncomputable section
variable {n j D w r M : ℕ} {H : Host n}

open scoped Classical in
/-- Four-way peeling. The two single-end frames are charged separately.
Frame cardinalities count *embedded connected intervals*. -/
theorem prune_frames (degree : ∀ x, H.G.degree x ≤ D) (F : Finset (Path H j)) (hj : 2 ≤ j) (w r : ℕ) :
    ∃ S ⊆ F, Rich S w r D ∧ #F ≤ #S + #(F.image Path.ends)*w + 4*n*D^(j-1)*r := by
  classical
  let l := frame (H := H) 1 0 (by omega : 1+0 ≤ j)
  let u := frame (H := H) 0 1 (by omega : 0+1 ≤ j)
  let b := frame (H := H) 1 1 (by omega : 1+1 ≤ j)
  obtain ⟨S,sub,loss,core⟩ := peel_four F Path.ends l u b w r r (2*r*D)
  refine ⟨S,sub,⟨fun p hp => (core p hp).1,?_⟩,?_⟩
  · intro p hp a c ha hc hpos h
    obtain ⟨_,hl,hu,hb⟩ := core p hp
    interval_cases a <;> interval_cases c
    · omega
    · simpa [u] using hu
    · simpa [l] using hl
    · simpa [b] using hb
  · have eqn : D^(j-1) = D^(j-2)*D := by rw [← pow_succ]; congr 1; omega
    calc
      #F ≤ _ := loss
      _ ≤ #S + (#(F.image Path.ends)*w + n*D^(j-1)*r + n*D^(j-1)*r + n*D^(j-2)*(2*r*D)) := by
        gcongr <;> first | exact card_paths degree _ | intro k hk; simpa only [mem_image] using hk
      _ = _ := by rw [eqn]; ring

open scoped Classical in
lemma Heavy.charge {F : Finset (Path H j)} (hh : Heavy F M) : 2*(#(F.image Path.ends)*(M/2)) ≤ #F := by
  classical
  let T := F.image Path.ends
  have enough (v : Fin n × Fin n) (hv : v ∈ T) : 2*(M/2) ≤ #(fiber F Path.ends v) := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv; exact (Nat.mul_div_le ..).trans (hh p hp).le
  calc
    _ = ∑ _ ∈ T, 2*(M/2) := by simp [T]; ring
    _ ≤ ∑ v ∈ T, #(fiber F Path.ends v) := sum_le_sum enough
    _ = #F := by
      conv_rhs => rw [card_eq_sum_card_image Path.ends F]
      apply sum_congr (by ext; simp [T]); intro v _; congr 1; ext p; simp

/-- A common denominator for pruning, the exceptional anchor set and the
size of the output neighbour set; independent of `A,M`, and the avoidance budget. -/
def scale (K L j : ℕ) := 32 * (L+1) * (K+1)^j

lemma scale_pos (K L j : ℕ) : 0 < scale K L j := by unfold scale; positivity

lemma le_scale {K L j t : ℕ} (ht : t ≤ j) : 32*L*(K+1)^t ≤ scale K L j := by
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 32 (Nat.le_succ L)) (Nat.pow_le_pow_right (Nat.succ_pos _) ht)

open scoped Classical in
/-- A positive-density core whose occurring frames have order `d` and `d²`
completions respectively (with explicit rounding by `scale`). -/
theorem prune_dense {d K L : ℕ} (reg : H.Regular d K) (F : Finset (Path H j)) (hj : 2 ≤ j)
    (dense : n*d^j ≤ L*#F) (heavy : Heavy F M) :
    ∃ S ⊆ F, Rich S (M/2) (d/scale K L j) ((K+1)*d) ∧ n*d^j ≤ 4*L*#S := by
  classical
  let D := (K+1)*d
  let r := d/scale K L j
  have deg (x) : H.G.degree x ≤ D := (reg x).2.trans (by dsimp [D]; gcongr; omega)
  obtain ⟨S,hS,hr,loss⟩ := prune_frames deg F hj (M/2) r
  have root := heavy.charge
  have raw : #F ≤ 2*#S + 2*(4*n*D^(j-1)*r) := by omega
  have small : 16*L*(K+1)^(j-1)*r ≤ d := by
    apply le_trans _ (Nat.mul_div_le d (scale K L j))
    exact Nat.mul_le_mul_right r (le_trans (by gcongr; decide) (le_scale (K := K) (L := L) (j := j) (Nat.sub_le j 1)))
  have budget : 4*L*(4*n*D^(j-1)*r) ≤ n*d^j := calc
    _ = n*d^(j-1)*(16*L*(K+1)^(j-1)*r) := by dsimp [D]; rw [mul_pow]; ring
    _ ≤ n*d^(j-1)*d := Nat.mul_le_mul_left _ small
    _ = _ := by rw [Nat.mul_assoc,← pow_succ,show j-1+1 = j by omega]
  refine ⟨S,hS,hr,?_⟩
  have h := dense.trans (Nat.mul_le_mul_left L raw)
  nlinarith only [h,budget]

end
end E571.PathCap
