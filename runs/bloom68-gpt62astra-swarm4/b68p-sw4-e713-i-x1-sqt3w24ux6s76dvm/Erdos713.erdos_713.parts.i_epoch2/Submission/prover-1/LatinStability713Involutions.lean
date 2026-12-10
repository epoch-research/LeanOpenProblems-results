import Submission.LatinStability713Metric
import Submission.LatinStability713Exact

/-! # The three-quarters lemma for an arbitrary finite group -/
noncomputable section
namespace LatinStability713
open Function
open scoped Classical

variable {G : Type*} [Group G] [Fintype G]

private theorem overlap (p : G → Prop) (h : prob (fun x ↦ ¬p x) < 1/2) (t : G) :
    ∃ x, p x ∧ p (t*x) := by
  have h₁ := prob_or (fun x ↦ ¬p x) (fun x ↦ ¬p (t*x))
  have h₂ : prob (fun x ↦ ¬p (t*x)) = prob (fun x ↦ ¬p x) :=
    prob_equiv (Equiv.mulLeft t) (fun x ↦ ¬p x)
  obtain ⟨x, hx⟩ := exists_not_of_prob_lt_one (lt_of_le_of_lt h₁ (by linarith))
  exact ⟨x, by simpa using hx⟩

/-- If strictly more than three quarters of the group square to one, every
member squares to one and all members commute. Strictness is essential. -/
theorem square_one_of_three_quarters (h : prob (fun x : G ↦ x*x ≠ 1) < 1/4) :
    (∀ x : G, x*x = 1) ∧ (∀ x y : G, x*y = y*x) := by
  have inv (x : G) (hx : x*x = 1) : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx
  have central (t : G) (ht : t*t = 1) (x : G) : Commute t x := by
    have bnd : prob (fun y ↦ ¬Commute t y) ≤ 2 * prob (fun y : G ↦ y*y ≠ 1) := by
      have htrans : prob (fun y : G ↦ (t*y)*(t*y) ≠ 1) = prob (fun y : G ↦ y*y ≠ 1) :=
        prob_equiv (Equiv.mulLeft t) (fun y ↦ y*y ≠ 1)
      apply (prob_mono (q := fun y ↦ y*y ≠ 1 ∨ (t*y)*(t*y) ≠ 1) ?_).trans
      · linarith only [prob_or (fun y : G ↦ y*y ≠ 1) (fun y : G ↦ (t*y)*(t*y) ≠ 1), htrans]
      · intro y; contrapose!; rintro ⟨hy, hty⟩
        have he := inv _ hty
        rw [mul_inv_rev, inv t ht, inv y hy] at he
        exact he.symm
    obtain ⟨y,hy,hxy⟩ := overlap (Commute t) (by linarith) x
    simpa using hxy.mul_right hy.inv_right
  have allsq (x : G) : x*x = 1 := by
    obtain ⟨y,hy,hxy⟩ := overlap (fun y : G ↦ y*y = 1) (by linarith only [h]) x
    have hc := (central y hy (x*y)).symm
    have he := hc.mul_pow 2
    have hyy : x*y*y = x := by rw [mul_assoc, hy, mul_one]
    rw [← pow_two] at hy hxy ⊢
    rw [hyy, hy, hxy, one_mul] at he
    exact he
  exact ⟨allsq, fun x ↦ central x (allsq x)⟩

end LatinStability713
#print axioms LatinStability713.square_one_of_three_quarters
